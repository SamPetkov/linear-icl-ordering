"""Directional costs for the three-point spectrum. Requires Matplotlib."""
from pathlib import Path
from fractions import Fraction as F

def costs(s, rho):
    delta = (rho+1)/6
    y = [x/(x+s) for x in (F(1,2), F(1), F(3,2))]
    h = sum(y)/3
    theta = sum(z*(1-z) for z in y)/3
    A = 1-h
    b = A/(A+theta)
    sigma = s*A
    t = sigma-delta
    v = t/sigma
    R = (rho+delta*(2*h-1))/(delta*(1-h)+t*b*theta)
    K = [(1-z)*(1+(1-v)*R+v*b*R*z)/v for z in y]
    return h+delta/s, K[1]-K[0], K[2]-K[1]

tau, d1, d2 = costs(F(24), F(2))
assert tau == F(60553,999600)
assert F(393,10**6) < d1 < F(394,10**6)
assert F(-445,10**6) < d2 < F(-444,10**6)
print("Exact tau and two differences",tau,d1,d2)

def bisect(func, lo, hi):
    val = func(lo)
    assert val*func(hi) < 0
    for _ in range(55):
        x = (lo+hi)/2
        if func(x)*val < 0:
            hi = x
        else:
            lo = x
    return (hi+lo)/2

def differences(rho):
    s = bisect(lambda u: costs(u, rho)[0]-float(tau), 10., 50.)
    return costs(s, rho)[1:]

if __name__ == "__main__":
    import matplotlib as mpl
    mpl.use("Agg")
    import matplotlib.pyplot as plt
    mpl.rcParams.update({"font.family":"sans-serif","font.size":10.2,
        "font.sans-serif":["Arial","Helvetica","DejaVu Sans"],
        "mathtext.fontset":"stix","pdf.fonttype":42,"axes.linewidth":0.8,
        "axes.spines.right":False,"axes.spines.top":False,
        "axes.grid":False,"axes.edgecolor":"#3A3C41","axes.labelcolor":"#20242C"})
    fig,ax = plt.subplots(figsize=(5.88,2.38))
    a,b = 1.84,2.16
    noise = [a+(b-a)*i/240 for i in range(241)]
    points = [differences(rho) for rho in noise]
    crossings = [bisect(lambda rho: differences(rho)[k],a,b) for k in range(2)]
    print("Approximate crossings",crossings)
    ax.axvspan(*crossings,color="#E1EEE9",lw=0)
    ax.axhline(0,color="#85868C",lw=.8)
    for k,(color,style,label) in enumerate([("#0077BB","-",r"$K(1)-K(1/2)$"),
                             ("#B64C12",(0,(4,2)),r"$K(3/2)-K(1)$")]):
        ax.plot(noise,[1000*d[k] for d in points],color=color,lw=1.65,ls=style,label=label)
        ax.scatter(crossings[k],0,marker=["o","s"][k],zorder=4,s=22,color=color,
                   linewidths=.7,edgecolor="white")
    ax.set(xlabel=r"Label noise variance $\rho$",ylabel=r"Cost difference $\times\,10^3$",
           xlim=(a,b),xticks=[1.84,1.92,2.,2.08,2.16],yticks=[-2,-1,0,1,2],ylim=(-2.2,2.2))
    ax.legend(loc="upper left",frameon=False,borderaxespad=.2,handlelength=2.1,
              handletextpad=.45,labelspacing=.15,fontsize=10.4)
    fig.subplots_adjust(left=.117,bottom=.228,top=.978,right=.966)
    fig.savefig(Path(__file__).with_name("crossings.pdf"),
                metadata={"CreationDate":None,"ModDate":None})
