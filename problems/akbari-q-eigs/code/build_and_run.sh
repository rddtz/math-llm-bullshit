#!/bin/sh
# Reproduce all computations. Requires nauty source (tested: nauty2_8_9 from
# https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz, retrieved 2026-11-27).
# Usage: NAUTY=/path/to/nauty2_8_9 ./build_and_run.sh
set -e
: "${NAUTY:?set NAUTY to a configured+built nauty source dir}"
HERE=$(cd "$(dirname "$0")" && pwd)
OUT="$HERE/out/$(date +%Y-%m-%d)"
mkdir -p "$OUT"
cd "$NAUTY"
OBJ="gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreier.o naurng.o"
FL="-O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -I."
cc -o geng_np $FL -DPRUNE=prune_nonpos geng.c "$HERE/prune_nonpos.c" $OBJ
cc -o geng_nu $FL -DPRUNE=prune_nu -DSUMMARY=summary_nu geng.c "$HERE/count_nu.c" "$HERE/prune_nonpos.c" $OBJ
cc -o geng_m  $FL -DPRUNE=prune_count -DSUMMARY=summary_count geng.c "$HERE/count_m.c" "$HERE/prune_nonpos.c" $OBJ
# 1. hereditary class nu <= 3 (pruned), n = 1..14
for n in $(seq 1 14); do echo "n=$n $(./geng_np -u $n 2>&1 | tail -1)"; done > "$OUT/class_nu_le3_counts.txt"
# 2. unpruned nu histogram over all graphs, n = 8..10
for n in 8 9 10; do ./geng_nu $n > "$OUT/nu_le3_n$n.g6" 2> "$OUT/nu_n$n.log"; done
# 3. exact m_G[0,d1] over all connected graphs, n = 2..10
for n in $(seq 2 10); do ./geng_m -c $n > "$OUT/m3_n$n.g6" 2> "$OUT/m_n$n.log"; done
# 4. (optional, ~20 min on 10 cores) n = 11 in 8 parts
# for r in 0 1 2 3 4 5 6 7; do ./geng_m -c 11 $r/8 > "$OUT/n11_m3_part$r.g6" 2> "$OUT/n11_part$r.log" & done; wait
