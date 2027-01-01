#!/usr/bin/env python3
"""Standalone verifier for : CA(155; 2, 176, 8)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 155
EXPECTED_K = 176
EXPECTED_V = 8
EXPECTED_SHA256 = "af5c607bf0c676a21c1fada36e1057cffc14857e6a54e2a9d0b99b6a06f86a02"
PAYLOAD_GZ_B64 = "H4sIAAAAAAACA+1dbZLkqA78zynqCHya+9/sVQkJ28A4S81MsxG8cGxs09WjsmUsi1QqsS/7/+MvHvkV3kd6He+f/Ssa99r7QP5Cf99b9O//DvokvpLxr70P5F/09+3n8e1b957Fn5/en5vw2vtA/kV/335+0OyNn7n7PpyJr72P2fjQ2kvvuRtpBh9vb0eTXnsfs/5t7QXysKeZ/H7XmeO194H8i+Z7Hz8Oyh4CZRLZ5Nfex+z8bf2bKG8IlEccL28s/RQochz0fXuNcf6ms5cp8paf3tHHOLoH/v1zpE/2G2MP6+zRvCXPf+avp5jhyOOfe7DbGHlXay/QbxxF4Pd/JtB6w5LvE0WOvcbIv1p7mXIKV+fvrnFXxsi/WnslRiSKvu/ZbPaNu5bn3vOhtZc5Q3OUy2Wza9yVMTq09gLN4cwYWjS7xl0ZI//q7QXOzj5rE2ssYz6JcsHw2m2M8TWdPVmzlMjtjeMVc2REeLcxOrT2Cm6WaS1d8l9LeFqm3M299hvjGayxVyJwFKTYBIoxFIvpd7uNkXd/Yu+o+W80u8YFV5HE50NrL5OXC1Z5UP6753tNxsi/WnvF45FixNvzZte4IGPkX629zKuNQNmaN/u+1yz75vnQ2ivri8Qe/uC/gddznub2bmNc/9TZy7xmdvTbT/67p19ljPz7E/slSyvrC08rjUx3KlG832uM/Ku1Jyvqg2qn3uzq13OMI4TGnqs5MzFNTIkYju+lfe02Rt7V2jvzYPrZ7OpXGSP/6u15isKJ65slTgRmnfjXbmPkX6298rtAq433vze7+lXG6NDac+RZx2vkYCxXUTP5/HjtNsb8NJ09V+MEvfdMqTBRrZPuxm5j5F+tvZOz8vnXwfjCQ6N7YGm9uNcYHVp7oXL8HOO/mXwfKZ9Ir93GyL96e4FmfcHPgtnVr+cYR2CNvYL0ZPKvpfx3z7ggY+Rdvb3Aq27KJ8yu7zUZI/9q7QVeYZQa3Af/3TMvkzHy70/sl0yYvG/shc8uefFOY9w/oLN31JpSqb+58p5jpL7wInYaI/9q7WXmmBR+Xza7+lXGyL9ae5mrcL7MfrNrXLAXLzwdevueK3CR8PVYGWmlbr/bGB1ae9w3xJ998l9Lc/wg7Ce+9hvjN5zGnmOUp6yRk9nXr5Zj5/Ohtec5ppcZ/Ml/94wLMkb+1dpzjApz5cPYS793yYz3GuP+Tp29cFk1B+I/FKZfoFwkvnYbI/9q7dm6XvbMf9hz3trKVXg+tPZk/pbKvjO7zlsZo+Mn9iUOF/6D599YmtW7jZF/tfbkrecKF9gIkpZZNWa3MfKv1l5gThCxUyn/3XPenmOcQWjsZUYsHfOrd523Mkbe1dqzzP7Nlf+QuRbnKFLvNsb6G1p7gXGL0j90IsKWdTf2GiP/au2FivMU/xY22sHfZV+7jZF/tfYi58Ou9r9FjhmC++w1Rv7V2jukclGqcmbXeStj5F+tPcerOcv+3XXeyhgdWnuBu+C498vsmjfIGPlXay8xV9Uxf2fXvOEc4wxNYy+Qvx3j69b0eh3P+nZ9fGr5cC2/vq3Htv17z3pvPV7Y6ju1/axtfbLtp2j5p2UFFhmpyYyECQcH60u1egaprt4c1efbfuZnPUB0vf3799nf6H72fFGdP/t8tvVPvGCLiZk4stb9Rm+y7efKFw0pZ9D1I/8h/6P7h65fOx/7/uHn+xeualrcYXWunS08n/75PRjboVhgej5bu/5u36fP+qO9fkLbD/l8vv37pcUL2+e71Str59OzPnLkjNVy31qi74zcCTTS931+fhNnwYUJ4cz661t9f+/+bP2Nns/R+cgK+ePfHq9H/Uo6f/d6bS2/VqfHi+YD7odv50+oHByps9uqvJHh+7mPD/ais9zr0+J+JV28RPEcxWttPNXqVWe+Ksdnd/C3WP5r9Dz07xPLCDCxpMzs+c36Z/b+zM4P8eNRlXNS5fGGwfOQK4Mvc+9bO18S+4UqnAbFTxTfULxA8RPFXxQPUHxF8V+0XUQrQzRfTs0M3fkkVqIsejF9fED+wnw43fsK6UOj51P7Ph3p80U+84MzXl9xXPdFf0Ybn6UKR+wpg54f9DmKD+hzrd45uj4Ub/rnNdfen4MzCOH6j/oHUP4fq0oBqSwb9O/79d/z+aN8RLu/BLKPzg9dX69XcNdzQPOpfx8l/i3pUcL8Aa1HUXxA54fipXb99xx/jiGC7lmj82BGur9oh6P40s8PV/OP9/8N5l/p8I3Z+4HwIu3+Kxh/POp1yPmIXTxf8x84VZbfkMmg982o31mTT509ZnaIaOP9knTrQ6TW2fv/jOKBVUeubD0Uj0bzN/IT8L5io53/WK/xOV9C+bM2n0PvOxw/RaU2MGcs87ek4exsY8vo/eBYM9ESf3IOP53Fb2fx41n8WnBewX0FBxZcGL2vRxFRlNDiYP8sLd6qxYNRfoDX98/xF8W73l8F7T1qzcEzipDrTlhP3z/yj+c+5PfPZhY/ncVvZ/HjWfxacF7Bfe2F8zuaHWg+FFtW1HjMLP4/W3+YrX/M1l+kTiEZldQx5O2GnrdRR3jkCmcY4JPa94V2PYrun3a9rX2fjvRRpYvF1c7AozJM0f3pn0dfZ90n/53FT2fx21n8eBa/PnFeW/uApNc1/AE//3N0DDzvA6up9vmZdj865H90/9D1a+cr1itq5/fZQyj9rtLTFmH9yg7yq4P9SD+b9fjravz5jve2eLC+3hS5H+Mg/AzFz9n65Gx9Db0f0POE10u21jWl9nZw5cINrhfjiVKVpqfAzOLTs/j4LD4/Wx8QHF1wdcHZBXfH+HE7n+S5orlstHgr+j4tHqvFm1F+r8WjBRdxVZUzVEzND+L9d/ivVES8mcWnZ/HxWXx+tj4gOLrg6oKzC+6uxQOcdG5y/vBNPf8pHqN4i/laz58j+3i/5+frG+mfXvW+td8fOasoK0K8f6x2f2uEZ2jreRhxRPuLof6gXK9Dzkfsju4Hev4OfqaZb21m8elZfHwWn5+tD8g1xtqd4i84o4PP4zF8Q1upQZv19dt/Wb9OX9Sv7/Xitp6sOx/Pv/OspNrz+34ff12NP9/x3hYP1j5vZaUdZZVh1uOvq/HnO97b4sHofT46P9HFD4P84ff5zWv53aHhU7d8a2191lZVr4JPrscHV+OjdzyyxSvR+Y7mp6z9/AA/0+IZs/jCLH94dv0tPF/BHlztcM2MlOvyE3vpLPIDfp8W35vFF2fxzVl8VXDIUNkl1z3yrHq9n6qKNXVrGe3818ZLFM9RvNbGU7xfdM/HEx3qs+M7sKX0Bd+hvV8Hz/zC/11/favvb+vPu7+160Vf9x4iHM6s59+u5h/f+b4tHxjdn94foipV+L+z+PgsPj+Lj8/i84KrC84uuLrg7Nr8M152lfSD/Pf38cHV+Ogdj2zxSt16XphVUTg8ZhZfnMU3Z/HFWXyz3T+o3+/xeX3U+9/xU0zPgVl/favvb+vPdv8mHV5y8Awu39TXj7X46Sx+O4sfz+LXV5xXzkfsju4Hiu+J348FwejzX+37aJbfOssvneW3nl2ajtkhwkvNldOuWb9H5rwmzh9m8dtZ/Hi2/2gWPxbcV3DgVPVHjiF+/E3/kMS1Uf6gxfdm8cVZfHMWXz1xyIKiCU554pb2ctX5C3wk8eqCsHqzXh9gtT7CXY+g1SvQ16sCV5DpfM16/u1q/vGd79vygXG8bfOdyPeh8H/X44Or8dE7HmlrDiF45XN8GjPkouyeatbjg6vx0Tse2eKV2vpjrFqqtO42Wn65lm+ifb9p8YY7coX7Nfvr81XzX6JmqO84B+NX//xlVkMjVM7M4nuz+OIsvjmLr5445MEKW67uR5gH8RHzE2KNi+9nwqy/vtX39+7P1t/j+ZDr/0d6M7bu9RTNen7oan7snY/a8lX1ejOJ77r7Sh/m3/NDV/Nj73zUlq+K8pH+fG290s/+b+v1F1brT9z1Hno9iOd8e+QfW2dwMuv5oav5sXc+astXfbY/qu+UVTTXps1/gb+4mr955Uu2fMqeDfi83pWuRN4R2fwX8NfV+PMV723xYG191fNeOaWTru+/+H38dTX+fMd7WzxYi0+evYVkyazHX1fjz3e8t8WDf4b/JtGwNuv1d1frD7d6v3c9YC2fXL6DO8fNenx7Nb5/x9NbvB3hT364IvT8JGSzXh9gtT7CXY+g1yt4zud7/NBdVoTOzPKXZvm7s/yeWf6ycKKE9yscnlzrPFp82V520sL9sf/++lbf37s/e3/rvs9yDC8rll6/7/f1F1brT9z1Hlo9iOf7EwfxJzLKU/Y/Xq9vvFrf+a6n3Ost6/hvslck79lgZvUT5vWNV+s73/WUW73l5/d3Guo/5JpTR7Nef2G1/sRd76HVg9DrhTjeu4WihFnPv13NP275vi0fWIffyTmVPSKxPox2/wctnjyLz8/WB1ztSBFsvCC/grtr1zuWozZ3iJtZ/dxZ/d5Z/eBZ/WLR+RXdX9EBFl3gP19vW70X5d+jxvRPfUiLf6H1m1Ue2vVbX93R4ANhqF+duN/YcuUist3R/ul4/rnabzuqz6/Q312tP9zq/V71gLX5YmI+4MHx4b+gb7Fa3+Oqp9Hqbej5AL5W6N0P4sPf199drT981/tt9YDR/Rrhv56jtx28337//b06f2nzhXs+8ZP9Axz3D430z35fn3C1PuNdD7HVS9TuX+DZuwWj7/tjf39/hNX7Q9z3Y2j3a8C7e/fxT1Yoo/xBu/7S6mXM8rO1/Ru4fpIYk/H8/jp74N2wfxvx844aR+Ngf8hZfR0t3j9G+L7n++met9HzXmar5brQ+Z2ZqxnP8bB//xb0mHebVusToHit5XMie9r1tH4/tHJVRz3Xg9mTiXMsvZ6NZ3uf/iEt/9FVdoAd7o+G5qd2/4Dv9Xvc8P2G+caBVY4s6/2G2s058t83z3dgDk8e9M///vp/Nf5xxxtaPALd39H7wNedzTLU79PWH/62fqd2P190/SM+XlWDq3tvyzoD78fQv29crYvkgf7O392PRvif9g/ZelTX17T1QJxfnCpRltcFiftUvtHXHuk1J87spH8zXWJBrFHIc37oWZHuqH1zx4XxIn+RePf1eMFJIzPoE/d8SD4Z+LkLtaIi154vFUfHdSxZEZ2Kh7n6Fu1fFLu3p+XfRvblUePuUXcuLh0vrkZ/e2Onn0hfYsWec9+WVLXBCy4XzP8AlGXvtyDVAAA="

def main():
    raw = gzip.decompress(base64.b64decode(PAYLOAD_GZ_B64))
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == EXPECTED_SHA256, f"SHA-256 mismatch: {sha} != {EXPECTED_SHA256}"
    lines = [l.strip() for l in raw.decode("ascii").splitlines() if l.strip()]
    assert len(lines) == EXPECTED_N, f"Row count mismatch: {len(lines)} != {EXPECTED_N}"
    rows = [[int(x) for x in l.split()] for l in lines]
    for r_idx, r in enumerate(rows):
        assert len(r) == EXPECTED_K, f"Row {r_idx} length mismatch: {len(r)} != {EXPECTED_K}"
        for val in r:
            assert 0 <= val < EXPECTED_V, f"Out-of-range symbol {val}"
    missing = 0
    for c1 in range(EXPECTED_K):
        for c2 in range(c1 + 1, EXPECTED_K):
            seen = set()
            for r in range(EXPECTED_N):
                seen.add((rows[r][c1], rows[r][c2]))
            if len(seen) < EXPECTED_V * EXPECTED_V:
                missing += EXPECTED_V * EXPECTED_V - len(seen)
    assert missing == 0, f"Verification FAILED: {missing} missing 2-way interactions"
    print(f"PASS : CA({EXPECTED_N}; 2, {EXPECTED_K}, {EXPECTED_V}) | "
          f"pairs={EXPECTED_K*(EXPECTED_K-1)//2} | tuples={EXPECTED_K*(EXPECTED_K-1)//2*EXPECTED_V**2} | "
          f"missing=0 | sha256={sha}")

if __name__ == "__main__":
    main()
