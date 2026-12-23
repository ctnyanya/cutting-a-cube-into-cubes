#!/bin/sh
# Rebuild ../index.html and ../index.zh.html (self-contained files with three.js inside). Needs node, npm and python3.
set -e; cd "$(dirname "$0")"; T=${BUILD_DIR:-$(mktemp -d)}; [ -d "$T/node_modules/three" ] || (cd "$T" && npm init -y >/dev/null && npm i three@0.188.0 esbuild >/dev/null)
cp main.js "$T/main.js"; (cd "$T" && npx esbuild main.js --bundle --minify --format=iife --legal-comments=inline --outfile=out.js --log-level=warning)
python3 - "$T/out.js" <<'P'
import sys,json
D=json.dumps({n:json.load(open(f'../../data/cuts/n{n}.json')) for n in range(2,14)},separators=(',',':'))
js=open(sys.argv[1],encoding='utf-8').read().replace('</script','<\\/script')
for a,b in (('template.html','index.html'),('template.zh.html','index.zh.html')):
    t=open(a,encoding='utf-8').read().replace('/*DATA*/',D).replace('/*JS*/',js); open('../'+b,'w',encoding='utf-8').write(t); print(b,len(t)//1024,'KB')
P
