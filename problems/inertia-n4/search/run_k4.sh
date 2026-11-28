#!/bin/sh
# Full K=4 canonical-augmentation run, split into MOD jobs at level SPLIT.
# Usage: sh run_k4.sh OUTDIR [K] [MOD] [PAR] [THR]
set -eu
OUT=$1; K=${2:-4}; MOD=${3:-64}; PAR=${4:-8}; THR=${5:-10}; SPLIT=9
mkdir -p "$OUT"
seq 0 $((MOD - 1)) | xargs -P "$PAR" -I{} sh -c "./pdcan $K 63 $OUT/part{} $SPLIT $MOD {} $THR && echo done {}" > "$OUT/progress.txt" 2>&1
