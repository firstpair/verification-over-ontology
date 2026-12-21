#!/bin/sh
set -eu
press=../firstpair/publishing
python=$("$press/scripts/ensure-python-env.sh" "$press/python")
typst compile --input version="$1" --input commit="$2" front.typ "$TMPDIR/front.pdf"
"$python" "$press/python/merge_book_pdf.py" --output "$3" "$TMPDIR/front.pdf" verification-over-ontology.pdf
