#!/usr/bin/env bash
# Every file in these archives comes from a Lean compilation in this run.
# The large exact decisions run one per machine at a time.
set -euo pipefail
cd "$(dirname "$0")/../laughlin/lean"
case "$1" in
  exchange)
    # The exchange library up to the point where it needs the bulk gap.
    LEAN_NUM_THREADS=3 lake --no-cache build Laughlin.{AffineIndependence,DriveCauchy,FlatWinding,FockWave,LoopCut,LoopReturn,MicroscopicLimit,PaceRun,PlanarExchange,PluralSphere,PolarDisk,PolarWeight,RoundThreshold}
    files=(.lake/build/{lib/lean,ir}/Laughlin)
    ;;
  interaction)
    # Common prerequisites of all 23 four-particle certificates.
    LEAN_NUM_THREADS=3 lake --no-cache build \
      OAI.Analysis.LaughlinFock.{Assembly,GramCache,IntegerCompression,LDL,TraceSymmetry,ThreeCertificate} \
      OAI.Analysis.LaughlinFock.Sparse{0833,0930,1027,1124,1317,1413,1508,1605,1703,1802,19,20,21,22,23}
    files=(.lake/build/{lib/lean,ir}/OAI)
    ;;
  cert-*)
    tar --zstd -xf "$RUNNER_TEMP/interaction.tar.zst"
    files=()
    IFS=- read -ra ids <<< "${1#cert-}"
    for i in "${ids[@]}"; do
      [[ "$i" =~ ^[0-9][0-9]$ ]]
      LEAN_NUM_THREADS=1 lake --no-cache build "OAI.Analysis.LaughlinFock.Certificate$i"
      files+=(.lake/build/{lib/lean,ir}/OAI/Analysis/LaughlinFock/Certificate"$i"*)
    done
    ;;
  *) exit 2 ;;
esac
tar --zstd -cf "$RUNNER_TEMP/$1.tar.zst" "${files[@]}"
