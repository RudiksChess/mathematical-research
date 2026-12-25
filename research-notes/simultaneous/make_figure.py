"""Regenerate the vector figure next to main.tex. Requires reportlab."""
from pathlib import Path
from collections import Counter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth

data=[
(14,13,12,11,9,6,5,6,6,4,7,3,8,9,2,1,2,2,10,11,12,13,14,7,5,8,4,10,3,12,1,13,7,5,8,4,9,3,10,1,11,14,15,15,15),
(14,13,12,11,9,7,6,7,7,5,4,5,5,8,9,2,1,3,10,11,12,13,14,6,4,8,3,10,2,12,1,13,6,4,8,3,9,2,10,1,11,14,15,15,15)]
out=Path(__file__).with_name("example.pdf")
c=canvas.Canvas(str(out),pagesize=(718,102),invariant=1)
c.setTitle("Two 3-uniform words with equal endpoint records")
ink,teal,amber="#223443","#14585A","#964421"
def label(x,y,t,color=ink,bold=False,s=12):
    c.setFont("Helvetica-Bold" if bold else "Helvetica",s)
    c.setFillColor(HexColor(color))
    c.drawCentredString(x,y,str(t))
def start(i):
    return 75+14*i+4*(i>=23)+4*(i>=42)
label(34,82,"Middle",ink,True,13)
for i,j,name,col,fill in [(0,23,"Prefix P",teal,"#E6F1EE"),
                          (23,42,"Completion R",ink,"#EDF0F4"),
                          (42,45,"Tail",amber,"#F9EADF")]:
    x=start(i)
    y=start(j-1)+14
    label((x+y)/2,82,name,col,True,13)
    c.setFillColor(HexColor(fill))
    c.rect(x,8,y-x,65,stroke=0,fill=1)
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.5)
    c.line(x,73,y,73)
for r,w in enumerate(data):
    assert set(Counter(w).values())=={3}
    y=52-r*32
    label(34,y,r+9,teal,True,15)
    for i,x in enumerate(w):
        different=data[0][i]!=data[1][i]
        label(start(i)+7,y,x,amber if different else ink,different,11.6)
c.save()
