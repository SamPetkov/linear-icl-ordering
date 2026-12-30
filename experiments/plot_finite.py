"""Reproduce the finite-size plot from summary.csv."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

base = Path(__file__).resolve().parent
with (base/"summary.csv").open() as f:
    data = [row for row in csv.DictReader(f) if row["sampler"] == "conditional"]

plt.rcParams.update({"font.family":"STIXGeneral", "mathtext.fontset":"stix",
                     "font.size":11, "pdf.fonttype":42, "axes.linewidth":.65,
                     "axes.spines.right":False, "axes.spines.top":False})
fig, ax = plt.subplots(figsize=(6.0,2.38))
fig.subplots_adjust(left=.128,bottom=.208,top=.964,right=.970)
ax.axhline(0,color="#aaaaaa", lw=.65, zorder=-1)
for rho, color, mark in [(3,"#006FA6","o"), (0,"#AD480D","s")]:
    block = [r for r in data if int(r["rho"])==rho]
    d = [int(r["d"]) for r in block]
    y = [float(r["mean"])*1000 for r in block]
    dy = [(float(r["high_95"])-float(r["mean"]))*1000 for r in block]
    pred = [float(r["prediction"])*1000 for r in block]
    ax.plot(d, pred, color=color, dashes=(4,2), lw=1.15, zorder=1)
    ax.errorbar(d,y,dy,fmt=mark,ms=4.4,color=color,elinewidth=1.15,
                capsize=3.0,capthick=1.05,zorder=3)
    ax.text(134,y[-1],fr"$\rho={rho}$",va="center",color=color,fontsize=11.4)
ax.set(xlabel=r"Input dimension $d$",ylabel=r"Risk gap $\times\,10^3$",
       xticks=[16,32,64,96,128],yticks=[-10,-8,-6,-4,-2,0,2,4,6],
       xlim=(10,151),ylim=(-10.8,6.1))
ax.tick_params(length=3,pad=3,width=.65,labelsize=10)
fig.savefig(base/"finite-size.pdf",metadata={"CreationDate":None,"ModDate":None})
plt.close(fig)
