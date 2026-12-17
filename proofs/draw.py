from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.colors import HexColor
from reportlab.lib.enums import TA_CENTER
import os,html,re
src=Path(__file__).resolve().parent/'SAIL_When_the_Mirror_Breaks_v1_0.txt'
for name,f in [('C','cambria.ttc'),('B','cambriab.ttf'),('I','cambriai.ttf'),('S','calibri.ttf'),('D','calibrib.ttf'),('M','consola.ttf')]:
    fm.registerFont(TTFont(name,str(Path(os.environ['WINDIR'])/'Fonts'/f)))
fm.registerFontFamily('C',normal='C',bold='B',italic='I',boldItalic='B')
fm.registerFontFamily('S',normal='S',bold='D',italic='S',boldItalic='D')
pages=src.read_text('utf8').split('\n\n----\n\n')[:9]
pages[0]=pages[0].split('\n\n',1)[1]
W,H=612,792
L=51
K=W-2*L
navy='#102D41';teal='#00675F';gray='#4C6070';ink='#162F3B';mint='#E2F2EF';snow='#EFF4F6';gold='#FFE8B6';rust='#77410C'
c=Canvas(str(src.with_suffix('.pdf')),pagesize=(W,H),invariant=1)
c.setTitle('When the Mirror Breaks | Preprint v1.0')
c.setAuthor('Michael S. Moniz')
def txt(x,y,v,font='D',s=10,col=navy,align='L'):
    c.setFillColor(HexColor(col));c.setFont(font,s)
    {'L':c.drawString,'C':c.drawCentredString,'R':c.drawRightString}[align](x,y,v)
def line(y):
    c.setLineWidth(.65);c.setStrokeColor(HexColor('#9EBCBB'));c.line(L,y,W-L,y)
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,stroke=0,fill=1)
def markup(t):
    t=html.escape(t)
    t=re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',t)
    for q,v in [('ᵢ₋₁','i−1'),('ᵢ','i'),('₂','2'),('₅','5'),('ⱼ₋₁','j−1'),('ⱼ₊₁','j+1'),('ₖ₋₃','k−3'),('ₖ₋₁','k−1'),('₃','3'),('ⱼ','j'),('ₖ','k'),('₁','1'),('₀','0'),('₄','4')]:
        t=t.replace(q,'<sub rise="2.35" size="9.5">'+v+'</sub>')
    return re.sub(r'((?:doi\.org/10\.[^\s]+|mathoverflow\.net/questions/\d+))',r'<a href="https://\1" color="#00675F">\1</a>',t)
def pg(n,base,real):
    if real:
        txt(L,759,'S.A.I.L.     /     MATHEMATICS',s=10,col=teal)
        txt(W-L,759,'MICHAEL S. MONIZ' if n==1 else 'WHEN THE MIRROR BREAKS',s=9,align='R')
        line(750);line(49)
        txt(L,30,'PREPRINT   /   v1.0',s=9.4,col=teal)
        txt(213,30,'NOT PEER REVIEWED',s=9.4,col=gray)
        txt(381,30,'16 DEC 2026',s=9.4,col=gray)
        txt(W-L,30,str(n)+'   /   9',font='D',s=10,align='R')
        if n==1:
            a='doi.org/10.5281/zenodo.25314572'
            txt(W-L,696,a,'D',10.8,teal,'R')
            c.linkURL('https://'+a,(W-L-fm.stringWidth(a,'D',10.8),692,W-L,707),relative=0,thickness=0)
        if n==9:
            txt(L,80,'© 2026 Michael S. Moniz   /   Paper CC BY-NC-SA 4.0   /   Lean and Python code Apache 2.0','S',10,gray)
            txt(L,64,'ORCID 0009-0002-7869-5183     ·     doi.org/10.5281/zenodo.25314572','S',10,teal)
            c.linkURL('https://orcid.org/0009-0002-7869-5183',(L,60,L+123,75),relative=0,thickness=0)
    y=737;tab=0
    for t in pages[n-1].splitlines():
        if not t:continue
        if t.startswith('% Degrees'):
            degrees=list(map(int,t.split('|')[1].split()))
            continue
        if t.startswith('% Weights'):
            edges=list(map(int,t.split('|')[1].split()))
            assert len(edges)==17 and degrees==[x+z for x,z in zip([0]+edges,edges+[0])]
            if real:
                rect(L,y-59,K,57,snow)
                x0=L+16;step=(K-32)/17;yc=y-39
                c.setLineWidth(1.15);c.setStrokeColor(HexColor(gray))
                c.line(x0,yc,x0+step*17,yc)
                for j,v in enumerate(edges):
                    txt(x0+step*(j+.5),yc+15,str(v),'D',10.5,gray,'C')
                for j,v in enumerate(degrees):
                    xc=x0+j*step
                    c.setFillColor(HexColor(teal if j%2==0 else navy))
                    c.circle(xc,yc,10.3,fill=1,stroke=0)
                    txt(xc,yc-3.4,str(v),'D',10.4,'#FFFFFF','C')
            y-=65
            continue
        if t.startswith('| '):
            if not tab:y-=3
            a=t[2:].split(' | ');tab+=1
            ww=[78,60,K-138] if len(a)==3 else [72]+[(K-72)/9]*9
            ht=18 if len(a)==3 else (26 if n==1 else 20)
            x=L
            for j,(v,w) in enumerate(zip(a,ww)):
                bgcolor=snow if tab%2==1 else '#F8FAFB'
                fg=ink
                if j==0 or (len(a)==3 and tab==1):bgcolor=navy;fg='#FFFFFF'
                elif n==3 and (tab,j) in [(2,1),(3,4)]:bgcolor=gold;fg=rust
                elif n==3 and (tab,j) in [(2,6),(3,9)]:bgcolor=mint;fg=teal
                elif n==3 and j==5 and tab>1:bgcolor=navy;fg='#FFFFFF'
                elif n==5 and tab==3 and j in [4,5]:bgcolor=mint;fg=teal
                elif n==1 and j in [2,7]:bgcolor=gold;fg=rust
                elif (n==1 and j in [5,6]) or (n==4 and tab==3 and j in [4,5]):bgcolor=mint;fg=teal
                font='D' if j==0 or (len(a)==3 and tab==1) else ('S' if len(a)==3 else 'M')
                size=10 if len(a)==3 else 11.8
                if real:
                    assert fm.stringWidth(v,font,size)<w-4,(v,w)
                    rect(x,y-ht+1,w-1,ht-1,bgcolor)
                    txt(x+(w-1)/2,y-ht*.5-size*.32,v,font,size,fg,'C')
                x+=w
            y-=ht
            continue
        if tab:y-=6;tab=0
        if t.startswith('# '):
            if real:txt(L,y-23,t[2:],'B',29,navy)
            y-=34;continue
        if t.startswith('@ '):
            if real:txt(L,y-10,t[2:],'D' if 'Moniz' in t else 'S',13.5 if 'Moniz' in t else 11,teal if 'Moniz' in t else gray)
            y-=16 if 'Moniz' in t else 23;continue
        if t.startswith('## '):
            if real:txt(L,y-18,t[3:],'B',19,navy)
            y-=28;continue
        if t.startswith('### '):
            if real:txt(L,y-12,t[4:],'D',14,teal)
            y-=19;continue
        if t.startswith('= '):
            if real:txt(W/2,y-12,t[2:],'C' if n==3 else 'M',12.5,teal,'C')
            y-=21;continue
        pad=0;size=base;lead=base*1.34;ft='C';col=ink;gap=7
        if n==2:lead=base*1.25;gap=5.5
        if t.startswith('! '):
            t=t[2:];pad=12;size=base+.2;lead=size*1.28
        if t.startswith('~ '):
            t=t[2:];ft='S';size=10.7;lead=13;col=gray
        if n==9 and t.startswith('['):ft='S';size=base-.55;lead=size*1.19;gap=5
        para=Paragraph(markup(t),ParagraphStyle('p',fontName=ft,fontSize=size,leading=lead,textColor=HexColor(col)))
        _,h=para.wrap(K-2*pad,780)
        if pad:
            if real:
                rect(L,y-h-16,K,h+16,mint);rect(L,y-h-16,3,h+16,teal)
            y-=8
        if real:para.drawOn(c,L+pad,y-h)
        y-=h+gap+(8 if pad else 0)
    return y
for n in range(1,10):
    size=11.9 if n==1 else 12.2
    while pg(n,size,False)<59 and size>9.8:size=round(size-.05,2)
    end=pg(n,size,True)
    print(n,size,end)
    assert end>49
    c.showPage()
c.save()
