"""Check the two-sided Green function and the continuous sign certificate exactly."""

from fractions import Fraction as F
from math import comb, factorial, prod

from verify import require
from verify_mixtures import optimal_trades


def lattice_parameter(rate):
    return (1 - rate) ** 2 / rate


def rational_green_check():
    # Prescribe interlacing poles of P and 1/P to keep their residues rational.
    atoms = [F(3, 4), F(1, 2)]
    rates = [F(9, 10), F(3, 5), F(1, 4)]
    poles = list(map(lattice_parameter, atoms))
    roots = list(map(lattice_parameter, rates))
    risk = prod(roots) / prod(poles)
    impact = []
    for a, pole in zip(atoms, poles):
        residue = prod(root - pole for root in roots) / prod(p - pole for p in poles if p != pole)
        impact.append(-residue / pole * a / (1 - a*a))
    weights = [prod(p - root for p in poles) / prod(x - root for x in roots if x != root)
               for root in roots]
    require(risk > 0 and min(impact + weights) > 0, "Interlacing or residue sign")

    for periods in (3, 8, 16):
        kernel = [int(i == 0) + sum(w * a**i for w, a in zip(impact, atoms))
                  for i in range(periods)]
        trades = optimal_trades(kernel, risk)
        reconstructed = [F(0)] * periods
        for end in (0, periods-1):
            z = [w * sum(q * a**abs(end-i) for i, q in enumerate(trades))
                 for w, a in zip(impact, atoms)]
            for rate, weight in zip(rates, weights):
                # Sum the exterior geometric tails in (1-r^h) in closed form.
                paired = (1-rate) * (trades[end] + sum(
                    field*(1-a)/(1-a*rate) for field, a in zip(z, atoms)))
                if end == 0:
                    paired += risk
                amplitude = weight * paired / (1/rate - rate)
                require(amplitude > 0, "Boundary coefficient")
                for i in range(periods):
                    reconstructed[i] += amplitude * rate**abs(i-end)
        require(trades == reconstructed, "Green reconstruction differs from constrained optimizer")
    print("Exact two-kernel, three-mode recovery of every trade at horizons 3, 8, 16.")


def continuous_stencil_check():
    # Direct polynomial integration independent of the beta integral in the proof.
    times = [F(5, 4), F(3, 2), F(7, 4)]
    for order in (2, 4, 8, 16, 32):
        p = order + 1
        norm = F(2, p+1)
        values = []
        for t in times:
            length = 2-t
            # Integral u^p (length-u)^(p+1) du over [0,length].
            integral = sum((-1)**j * comb(p+1, j) * length**(2*p+2) / (p+j+1)
                           for j in range(p+2)) / (p+1)
            beta = F(factorial(p)**2, factorial(2*p+2)) * length**(2*p+2)
            require(integral == beta, "Continuous kernel convolution")
            values.append(norm**2 - integral)
        gap = -(values[0] - 2*values[1] + values[2])
        require(gap > 0, "Negative second-order term")
        epsilon = min(1/(4*norm), gap/(16*norm**3))
        error = 4*(epsilon*norm)**3 / (1-epsilon*norm)
        require(-epsilon**2*gap + error < 0, "Continuous midpoint sign certificate")
    print("Exact integral and strict remainder bound at monotonicity orders 2, 4, 8, 16, 32.")


if __name__ == "__main__":
    rational_green_check()
    continuous_stencil_check()
