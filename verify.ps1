param(
    [Parameter(Mandatory)][string]$MathlibPackages,
    [string]$Lean = 'lean'
)

$ErrorActionPreference = 'Stop'
$packages = (Resolve-Path -LiteralPath $MathlibPackages).Path
Push-Location -LiteralPath $PSScriptRoot
$previousLeanPath = $env:LEAN_PATH
try {
    New-Item -ItemType Directory -Force -Path '.lean-verification/AntiRamsey' | Out-Null
    $build = (Resolve-Path -LiteralPath '.lean-verification').Path
    $libraryPaths = Get-ChildItem -LiteralPath $packages -Directory |
        ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
        Where-Object { Test-Path -LiteralPath $_ }
    $env:LEAN_PATH = (@($build) + @($libraryPaths)) -join [IO.Path]::PathSeparator
    $modules = @(
        'Basic', 'CyclicParity', 'ProgressiveInduction', 'Charging',
        'ExternalStatements', 'Intersecting', 'LowerBound', 'Reduction',
        'Finish', 'GlobalStability', 'Propagation', 'BestPartition',
        'InteriorStatements', 'LinkStability', 'RamseyNumber', 'Main',
        'ReplacementCounting', 'WindowPatterns', 'LocalExtensionBase',
        'EmbeddingCompletion', 'LocalExtension', 'Reachability', 'VertexDegree',
        'ErdosSimonovitsSos', 'PartiteRemoval', 'SixVertexParity', 'ExternalLink',
        'Successor', 'PairDegree', 'Assemble', 'CycleBlowup', 'DenseGrid',
        'PageRotation', 'SixVertexStability', 'OrderedSix', 'SixPageTransfer',
        'Palette', 'TaoRemoval', 'TaoRegularity', 'TaoDoubling', 'TaoCounting',
        'TaoBundleDoubling', 'TaoScales', 'TaoFrozenCut', 'TaoCountingComplete',
        'TaoAtomCountingBridge', 'TaoRemovalProof', 'HypergraphRemoval',
        'C6DensityCertificate', 'Theorem'
    )
    foreach ($module in $modules) {
        & $Lean -o ".lean-verification/AntiRamsey/$module.olean" "AntiRamsey/$module.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean failed on $module." }
    }
    & $Lean -o '.lean-verification/AntiRamsey.olean' 'AntiRamsey.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed on the library entry point.' }
    & $Lean 'Audit.lean'
    if ($LASTEXITCODE -ne 0) { throw 'Lean failed on Audit.lean.' }
} finally {
    $env:LEAN_PATH = $previousLeanPath
    Pop-Location
}
