import json,sys
d=json.load(open(sys.argv[1])); o=[f"{d['n']} {d['UB']} {len(d['steps'])}"]
for s in d['steps']: o.append(' '.join(map(str,[len(s['F'])]+[a for t in s['F'] for a in t]+[s['D']]+s['mu']+[len(s['w'])]+[a for k,v in s['w'].items() for a in (k,v)])))
open(sys.argv[2],'w').write('\n'.join(o)+'\n')
