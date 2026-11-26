"""Reproduce the paper's examples with the Python standard library."""

from math import exp, expm1, isclose, log, log1p


def main():
    premium, intensity, beta, x, alpha = 2.0, 1.0, 1.0, 1.0, 0.4
    rho = intensity / (premium * beta)
    adjustment = beta - intensity / premium
    critical_rate = premium * adjustment

    def ruin(reserve):
        return rho * exp(-adjustment * reserve)

    dividend = log(alpha / ruin(x)) / adjustment
    assert 0 <= dividend <= x
    assert isclose(ruin(x - dividend), alpha)
    print(f"Critical discount rate {critical_rate:g}")
    print(f"Optimal initial dividend in the high-discount regime {dividend:.9f}")

    delay, reduction = 1.0, 0.01
    post_first_payment = x - dividend + reduction
    pre_second_payment = post_first_payment + premium * delay
    extra = log1p(exp((intensity + critical_rate) * delay)
                  * expm1(adjustment * reduction)) / adjustment
    assert 0 < extra <= pre_second_payment
    no_claim = exp(-intensity * delay)
    risk = ruin(post_first_payment) + no_claim * (
        ruin(pre_second_payment - extra) - ruin(pre_second_payment)
    )
    assert isclose(risk, alpha, abs_tol=1e-13)
    for q in (0.5, critical_rate, 2.0):
        value = dividend - reduction + exp(-q * delay) * no_claim * extra
        if q < critical_rate:
            assert value > dividend
        else:
            assert value <= dividend
        print(f"q={q:g}  two-payment value={value:.9f}  ruin={risk:.9f}")

    n, q = 15, 1.0
    tail = (intensity / (intensity + q)) ** n * (
        x + premium / q + premium * n / (intensity + q)
    )
    assert isclose(tail, 18 / 32768)
    print(f"Claim-depth error at n={n} and q={q:g}  {tail:.9f}")


if __name__ == "__main__":
    main()
