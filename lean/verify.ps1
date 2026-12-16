[CmdletBinding(DefaultParameterSetName='Verify')]
param(
    [Parameter(ParameterSetName='Refresh')][switch]$Refresh,
    [Parameter(ParameterSetName='Hashes')][switch]$HashesOnly,
    [string]$Lean = 'lean',
    [string]$MathlibPath = $env:LEAN_PATH,
    [ValidateRange(1,64)][int]$Threads = 4
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$Root = [IO.Path]::GetFullPath($PSScriptRoot)
$Utf8 = [Text.UTF8Encoding]::new($false, $true)
$LogName = 'logs/verify.log'
$CertName = 'certs/files.sha256'
$LF = [string][char]10

function Get-RelativeInventory {
    $list = [Collections.Generic.List[string]]::new()
    foreach ($file in Get-ChildItem -LiteralPath $Root -File -Force -Recurse) {
        $rel = $file.FullName.Substring($Root.Length + 1).Replace('\','/')
        if ($rel -cne $CertName) { $list.Add($rel) }
    }
    $list.Sort([StringComparer]::Ordinal)
    return $list.ToArray()
}

function Get-DigestText {
    $lines = [Collections.Generic.List[string]]::new()
    $sha = [Security.Cryptography.SHA256]::Create()
    try {
        foreach ($name in Get-RelativeInventory) {
            $bytes = [IO.File]::ReadAllBytes((Join-Path $Root $name))
            $digest = [BitConverter]::ToString($sha.ComputeHash($bytes)).Replace('-','').ToLowerInvariant()
            $lines.Add($digest + '  ' + $name)
        }
    } finally { $sha.Dispose() }
    return ($lines.ToArray() -join $LF) + $LF
}

function Assert-Bytes([string]$Name, [string]$Value) {
    $path = Join-Path $Root $Name
    if (-not [IO.File]::Exists($path)) { throw "Missing $Name" }
    $a = [IO.File]::ReadAllBytes($path)
    $b = $Utf8.GetBytes($Value)
    if ($a.Length -ne $b.Length -or
        [Convert]::ToBase64String($a) -cne [Convert]::ToBase64String($b)) {
        throw "Byte mismatch for $Name"
    }
}

function Write-ReleaseText([string]$Name, [string]$Value) {
    $path = Join-Path $Root $Name
    [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($path))
    [IO.File]::WriteAllText($path, $Value, $Utf8)
}

function Test-Inventory {
    $cert = Get-DigestText
    Assert-Bytes $CertName $cert
    Write-Host ('SHA-256 verified for {0} files.' -f @($cert.TrimEnd().Split([char]10)).Count)
}

if (-not $Refresh) { Test-Inventory }
if ($HashesOnly) { return }

$ModuleText = @'
Radical.Numbers
Radical.Base
Radical.Grid
Radical.Domain
Radical.Magnitude
Radical.Rows
Radical.Plane
Radical.Basis
Radical.Mark
Radical.Scale
Radical.Fractions
Radical.Cluster
Radical.Arcs
Radical.Tones
Radical.Parseval
Radical.Variation
Radical.Sampling
Radical.Main
PalSieve.Basics
PalSieve.Short
PalSieve.Mirror
PalSieve.Windows
PalSieve.Groups
PalSieve.Maxima
PalSieve.Tail
PalSieve.Population
PalSieve.Mobius
PalSieve.Basel
PalSieve.Euler
PalSieve.Truncation
PalSieve.Blocks
PalSieve.Saving
PalSieve.Transfer
PalSieve.Digits
PalSieve.Strings
PalSieve.Orthogonal
PalSieve.Means
PalSieve.Correlations
PalSieve.Permutation
PalSieve.Spectrum
PalSieve.Coefficients
PalSieve.Mixture
PalSieve.Balance
PalSieve.Joint
PalSieve.Overlap
PalSieve.Gain
PalSieve.Contraction
PalSieve.Col
PalSieve.Decay
PalSieve.Window
PalSieve.Weighted
PalSieve.Fibers
PalSieve.Reduction
PalSieve.Halving
PalSieve.Product
PalSieve.AllDigits
PalSieve.Frames
PalSieve.Complete
PalSieve.OddLengths
PalSieve.Transform
PalSieve.Envelope
PalSieve.Fourier
PalSieve.Carries
PalSieve.Packing
PalSieve.Moments
PalSieve.Spacing
PalSieve.ThreeRanges
PalSieve.Fifth
PalSieve.Interfaces
PalSieve.Suprema
PalSieve.Ranges
PalSieve.Dense
PalSieve.Counterexample
PalSieve.Conventions
'@
$Modules = $ModuleText.Trim() -split '\s+'

function Test-Sources {
    $known = @{}
    foreach ($m in $Modules) {
        if ($known.ContainsKey($m)) { throw "Repeated module $m" }
        $rel = $m.Replace('.','/') + '.lean'
        foreach ($line in [IO.File]::ReadAllLines((Join-Path $Root $rel), $Utf8)) {
            if ($line -cmatch '^import ((?:Radical|PalSieve)\.\w+)$' -and
                -not $known.ContainsKey($Matches[1])) {
                throw "Dependency out of order in $m"
            }
        }
        $known[$m] = $true
    }
    $n = 0
    foreach ($path in Get-RelativeInventory) {
        if ($path -match '\.(o|i)lean(\.|$)') { throw "Build product in source tree" }
        if ($path -cnotmatch '\.lean$') { continue }
        if ($path -cin @('Check.lean','Kernel.lean')) { continue }
        $n++
        if (-not $known.ContainsKey($path.Substring(0,$path.Length-5).Replace('/','.'))) {
            throw "Unlisted source $path"
        }
    }
    if ($n -ne $Modules.Count) { throw 'Missing proof module' }
}

function Invoke-Compiler([string]$CommandLine) {
    $psi = [Diagnostics.ProcessStartInfo]::new()
    $psi.FileName = $Binary
    $psi.WorkingDirectory = $Root
    $psi.Arguments = $CommandLine
    $psi.UseShellExecute = $false
    $psi.CreateNoWindow = $true
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.StandardOutputEncoding = $Utf8
    $psi.StandardErrorEncoding = $Utf8
    $psi.EnvironmentVariables['LEAN_PATH'] = $Search
    $psi.EnvironmentVariables['LEAN_NUM_THREADS'] = [string]$Threads
    foreach ($key in 'TEMP','TMP','TMPDIR') { $psi.EnvironmentVariables[$key] = $Build }
    $proc = [Diagnostics.Process]::Start($psi)
    try {
        $stdout = $proc.StandardOutput.ReadToEndAsync()
        $stderr = $proc.StandardError.ReadToEndAsync()
        $proc.WaitForExit()
        $outText = $stdout.GetAwaiter().GetResult().Replace("`r`n","`n")
        $errText = $stderr.GetAwaiter().GetResult()
        if ($proc.ExitCode -ne 0 -or $errText.Length -ne 0) {
            throw ("Lean failed with exit code {0}.`n{1}`n{2}" -f $proc.ExitCode,$outText,$errText)
        }
        return $outText
    } finally { $proc.Dispose() }
}


Test-Sources
$Binary = (Get-Command -Name $Lean -CommandType Application -ErrorAction Stop |
    Select-Object -First 1).Source
$Work = [IO.Path]::GetFullPath((Join-Path $Root '../work'))
[void][IO.Directory]::CreateDirectory($Work)
if (([IO.File]::GetAttributes($Work) -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
    throw 'Use a regular directory for temporary builds.'
}
$Token = 'verify-' + [Guid]::NewGuid().ToString('N')
$Build = Join-Path $Work $Token
$Paths = [Collections.Generic.List[string]]::new()
$Paths.Add($Build)
foreach ($d in ([string]$MathlibPath).Split([IO.Path]::PathSeparator)) {
    if ([string]::IsNullOrWhiteSpace($d)) { continue }
    $d = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($d)
    if (-not [IO.Directory]::Exists($d)) { continue }
    foreach ($ns in 'PalSieve','Radical') {
        if ([IO.Directory]::Exists((Join-Path $d $ns))) {
            throw "Remove existing $ns modules from the library search path."
        }
    }
    $Paths.Add($d)
}
if ($Paths.Count -eq 1) { throw 'Supply Mathlib v4.24.0 via LEAN_PATH or -MathlibPath.' }
$Search = $Paths.ToArray() -join [IO.Path]::PathSeparator
$Flags = '--trust=0 -DwarningAsError=true'
$Lines = [Collections.Generic.List[string]]::new()
if (Test-Path -LiteralPath $Build) { throw 'Build directory already exists.' }
[void](New-Item -ItemType Directory -Path $Build -ErrorAction Stop)
try {
    if (@(Get-ChildItem -LiteralPath $Build -Force).Count -ne 0) { throw 'Build directory is not empty.' }
    $version = (Invoke-Compiler '--short-version').Trim()
    if ($version -cne '4.24.0') { throw 'Lean 4.24.0 required.' }
    $Lines.Add("Lean $version $Flags")
    $Lines.Add('Empty build directory. Source order follows dependencies.')
    foreach ($ns in 'Radical','PalSieve') {
        [void][IO.Directory]::CreateDirectory((Join-Path $Build $ns))
    }
    $index = 0
    foreach ($m in $Modules) {
        $index++
        $source = $m.Replace('.','/') + '.lean'
        $dest = Join-Path $Build ($m.Replace('.','/') + '.olean')
        $msg = Invoke-Compiler "$Flags -o `"$dest`" `"$source`""
        if ($msg.Length -gt 0) { throw "Unexpected compiler output for $m`n$msg" }
        if (-not [IO.File]::Exists($dest)) { throw "Missing build product for $m" }
        $Lines.Add("PASS $m")
        Write-Host ('[{0}/{1}] {2}' -f $index,$Modules.Count,$m)
    }
    Write-Host 'Checking public statements and dependencies...'
    $dest = Join-Path $Build 'Check.olean'
    $check = Invoke-Compiler "$Flags -o `"$dest`" Check.lean"
    if (-not [IO.File]::Exists($dest)) { throw 'Missing Check module.' }
    $source = [IO.File]::ReadAllText((Join-Path $Root 'Check.lean'),$Utf8)
    $checks = [regex]::Matches($source,'(?m)^#print axioms ([A-Za-z0-9_.]+)\r?$')
    $found = [regex]::Matches($check,'(?m)^''([A-Za-z0-9_.]+)'' depends on axioms: \[propext, Classical.choice, Quot.sound\]$')
    if ($checks.Count -ne 198 -or $found.Count -ne $checks.Count -or
        ([regex]::Matches($check,'(?m)^''.*'' depends on axioms: ')).Count -ne $checks.Count -or
        $check.Contains('does not depend on any axioms')) {
        throw ('Unexpected dependency list. Expected {0}, found {1}.' -f $checks.Count,$found.Count)
    }
    $seen = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    for ($i=0; $i -lt $checks.Count; $i++) {
        $name = $checks[$i].Groups[1].Value
        if (-not $seen.Add($name) -or $found[$i].Groups[1].Value -cne $name) {
            throw "Repeated or mismatched dependency report for $name"
        }
    }
    $Lines.Add('--- Check.lean ---')
    $Lines.Add($check.TrimEnd([char]10))
    $Lines.Add("PASS Check.lean ($($checks.Count) exact dependency lists)")
    Write-Host 'Replaying declarations in the kernel...'
    $replay = Invoke-Compiler "$Flags --run Kernel.lean `"$Build`""
    $expect = 'Kernel replay OK for 74 modules, 1364 declarations, 1141 theorem entries, 4 exact repeats.' +
        $LF + 'All replayed declarations together use [propext, Classical.choice, Quot.sound].'
    if ($replay.TrimEnd([char]10) -cne $expect) { throw "Unexpected kernel report`n$replay" }
    $Lines.Add('--- Kernel.lean ---')
    $Lines.Add($replay.TrimEnd([char]10))
    $report = ($Lines.ToArray() -join $LF) + $LF
    if ($Refresh) {
        Write-ReleaseText $LogName $report
        Write-ReleaseText $CertName (Get-DigestText)
    }
    Assert-Bytes $LogName $report
    Test-Inventory
    Write-Host $expect
    Write-Host "Verified $($checks.Count) dependency lists and exact log bytes."
} finally {
    $resolved = (Resolve-Path -LiteralPath $Build -ErrorAction Stop).ProviderPath
    if ($resolved -cne $Build -or [IO.Path]::GetDirectoryName($resolved) -cne $Work -or
        [IO.Path]::GetFileName($resolved) -cne $Token -or
        (([IO.File]::GetAttributes($resolved) -band [IO.FileAttributes]::ReparsePoint) -ne 0)) {
        throw 'Temporary build path changed.'
    }
    Remove-Item -LiteralPath $resolved -Recurse -Force
}
