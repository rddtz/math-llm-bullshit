#!/bin/sh
# Parallel one-vertex extension of the connected class {nu <= K}.
# Usage: extend_level.sh <extend_binary> <dir> <n> <jobs>
# Reads <dir>/c<n>.g6, writes <dir>/c<n+1>.g6 (canonical, deduplicated).
set -e
B=$1; D=$2; n=$3; J=$4; N=$((n+1))
L=$(wc -l < "$D/c$n.g6"); split -l $(( (L + J - 1) / J )) "$D/c$n.g6" "$D/tmp_c${n}_"
for f in "$D"/tmp_c${n}_*; do "$B" < "$f" | sort -u > "$f.out" & done
wait
sort -u -m "$D"/tmp_c${n}_*.out > "$D/c$N.g6"
rm -f "$D"/tmp_c${n}_*
echo "n=$N $(wc -l < "$D/c$N.g6")"
