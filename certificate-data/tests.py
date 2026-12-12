from pathlib import Path
import json, tempfile

from audit import audit
from verify import overlaps,verify
import itertools
with tempfile.TemporaryDirectory() as tmp:
    file=Path(tmp)/'case.json'
    count=0
    for n in range(1,9):
        for h in itertools.product(range(3), repeat=n):
            if sum(h)!=n:continue
            file.write_text(json.dumps(dict(N=n,D=2,H=h)))
            score,values=audit(file)
            target=[sum(h[i]*(2-h[i-k]) for i in range(n) if 0<=i-k<n) for k in range(1-n,n)]
            if not list(overlaps(h,2))==target==[values[k] for k in range(1-n,n)]:
                raise ArithmeticError('coefficient mismatch')
            count+=1
    print(count,'exhaustive profiles')
    p=json.loads(Path(__file__).with_name('construction.json').read_text())
    bad=[dict(p,N=p['N']+1),dict(p,D=0)]
    for v in (-1,p['D']+1,0.5,p['H'][0]+1):
        bad.append(dict(p,H=[v]+p['H'][1:]))
    for item in bad:
        file.write_text(json.dumps(item))
        for func in (verify,audit):
            try:func(file)
            except ValueError:continue
            raise RuntimeError('missed invalid input')
    print('rejected', len(bad),'invalid profiles by both routes')
