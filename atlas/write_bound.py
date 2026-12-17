"""Dimensionless overdamped cubic memory. Unit scale, no stochastic forcing."""
from cmath import exp
from math import pi, ceil


def simulate(speed, start=0., side=1, step=.002):
    if speed <= 0 or step <= 0 or side not in (1,-1):
        raise ValueError('positive speed and step, side ±1 required')
    duration = 4*pi/speed
    count = max(200,ceil(duration/step))
    dt = duration/count

    def rate(t,z):
        q = side*exp(.5j*speed*t)
        r = z**3-3*z-2*(side-q)
        dz = -(3*(z*z-1)).conjugate()*r
        return dz, -2*(r.conjugate()*(-1j*speed*q)).real, 2*abs(dz)**2

    z = complex(start)
    work = loss = peak = 0.
    for i in range(count):
        t = dt*i
        a = rate(t,z)
        b = rate(t+dt/2,z+a[0]*dt/2)
        c = rate(t+dt/2,z+b[0]*dt/2)
        d = rate(t+dt,z+c[0]*dt)
        dz,dw,dl = [dt*(u+2*v+2*w+x)/6 for u,v,w,x in zip(a,b,c,d)]
        z += dz
        work += dw
        loss += dl
        peak = max(peak, abs(z**3-3*z-2*side*(1-exp(.5j*speed*(t+dt)))))
    label = -1 if z.real < -1 else 1 if z.real > 1 else 0
    return label, peak, work, loss, abs(z**3-3*z)**2


if __name__ == '__main__':
    for v in (1,2,4,8,16,32,64,128,256,512,1024):
        print(v,*(round(x,6) for x in simulate(v)))
