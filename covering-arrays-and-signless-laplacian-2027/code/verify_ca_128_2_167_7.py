#!/usr/bin/env python3
"""Standalone verifier for : CA(128; 2, 167, 7)."""
import base64, gzip, hashlib, sys

EXPECTED_N = 128
EXPECTED_K = 167
EXPECTED_V = 7
EXPECTED_SHA256 = "571978906630a1841741ed6b44d23df3c49d950f3de87b38492438cb7bbda58a"
PAYLOAD_GZ_B64 = "H4sIAAAAAAACA9VdWZakOAz89ynyCN7vf7RJjCS8gAg8OdT48aq7s6sKjKw1tNh+7LJXKl/x+6en/8l/sIbwcd/n+u3LuM+K1/Ye4fsm7vtnLlSN5b10ao73OP+OU35yvEssf8eNqsZ/Vrw22uXy90bBWHjEF+q+LyGZnvqlqQmfFS9fZHvjRpbzRFTVrnZHLMyd2k/y7vrt50z8rHjZQsdAmjKT5LvyP9dXuyP5J9RMZR2prCKZ9FnxyiRfjv69y1u44c1+R35BzX1HfdE0weTPilcocusKj8VGh+n2t75+Q83dBu7rSMYW2Q+k11f5FIkvWi5xxK9vrmT3LEhSzIq0ZK8kn3LSuyvxRWv4XeeYFWnJfBg7mXN/tpJde3uzIi13z9IVjuip+fZK9q9YKBrMirQMp3qTY5J3V+KLRXQlssxmTVpakq9WX7LMvbmSQH7uZoU2D2lFq+7FfrvBY3l3JVH0y1fTmN0q7b5v+qzyKV9G8G+vZI/IQnlyNmtRkT/FS2q+vZI9Rt2pGcyKnLkjRtf40psrYS8iFJu+Imc6QpHOrrdXQnTcpcWsyJleoebbK7HkIW32L5g1OfOamu/LiKO/c/GQVrRD19R8eyWe5Lz4wMYWm7THajsKu8Kn1GG/vsJ/311JKH/6PQdgVqLh8SmQb7JflqQ/0Lu9uxKmaSpZtrW40op/V/NmIt50f7ASV+TcFd5cUc6t0O/gx8CW4OWVMAbjC765opy7IYeZKZfg/2AljvLQG765opwf6E3o5D3+wUocPXWrTlhTzkNj05lbM+Eh764kE3Kw+ZuWcGNPmcA1PnEWl1Gx/drrE95dSaK6nVIrYdajZJ0X902GPP3BSpLs5peqZj1KuoobmSMjeSnx9ZUwb5b6BLMeJX1Fv0A0POj69kqSxER7lm1lWU9E0fp6dyVMzWLXzYqUdA01c6NF0x/IepZYaEWt6UVzusYSBcotvLuSRNZvywAftcZRaiL//5+O2iw/1Gq9vZJAdvFLYbMaHS3lDpJwRUvNt1fiCw5ImX2zGh33T9eVnW+vhOuQ9lqP9aTcdnWxLTXfX1c46nPNelLuGgq6jppvr8STPdqwua0OaW3utIOsv7uS0j3AO2tWtEFOkfS3V2LJEhbKmtJLQFlA91nlU1sF76t/v70ST3XxhaJmHQrWn2paOsEYuVPj3ZVwxeGGva/Ekcenljf3HDfz6bsrcZSNjtTLtiI9c8edu4Rnyma+uZIkujOWLNuK9Oy7h7Lw69sr4X+VDiazngWyQy+WrSzR2yvZq3WoltOsaNHtSXdbEml/dyVB8NVUuq+ue+B6eeq7cOuK3rb2vOWc687Rvr6t9cLb7G77vSxoA1f9JeqCavs06qu9o9YVq62kvRxVktnSA6yt+a5vtPb42hrKNm/TWozrt9V6TPtdP7BvT3fyQ890vxJt7/De4fP+zZIvNRpXaf3c+C5oNNIodvfu3NWSaN3hJM7UpERbc89/1/LLUl/su9HeQHs6zn8at2i7rr3fnsHORNcaedAktvdSr98Alxkr1LSDpPeVpdc7qz1Bo7umb7W7jPvsSNaPWSVaBff4tH/TG19zzr66UkFjNHnSOsS1GQ8ajXALpd3FSZScJBfk6P+vL1zuNQnqtSF3rW+ZDG0XtL3sJwhcP0/ro9e0gMabXBPHUbqnPdX5CLejGq/0nJMpHnLDzBmcDtrzNAul3UXjiJF3DgsXxYOzql7ReFOju+5nZdrrVHKW6C5ou4fNdvH/YiZMT5f6nlH0p+vugM+20KdNtPN6+tkCnnLRvU3X7Ciu/7S7aHpae8KYS7OyYu5zTCcVnde+mibp/e9d/2SWHf3+pNE0v8Yr2pv/xsvTpDSLpEfqIfBk4/GoTPtJTV/0dwnHFCEzK8341fbn/kazBKqYjOInJeK38beycOLIm7aa/3N9tTvihq74xJPkjGY57yKqK6nB46vZGIB7Wiz5R44kLj2IFWanro13CYQEJqNRBUc9cC2gxZL4ExwhOXVnWzyJMDTNj+tzbYdsVcnTT5fCJ7n9JsJ5MmFsfD8nyLuTWiCNq/RYdWY2oq16akLB3lGq4FOwdGuMeqaahuB+x3oGZz5BkWZRRBz3CiQDRV6MtkPaXbRV47ug2W1NX/iq5pzzsJk0AOqF47G4jkJU8xYN/q64FsAlVo8etbgsiBWPJG+JJhNd60Y8RsNxZa4iLd6a+Q36g2tffV4g28jR7vTcEgi5YWQzn8Y+OHdob3BH6UR4YE9NjY+05z21H8/3pPeXjvm2B8LpbrS0vj9ofN/b9CzTYb3BuRHPGeGUxune05YR93oGdLrhOM170n5Pw46t5PbsI705iyDgGSscn3PSBxFFb/KMJxQF03hf9yfGfSaraPA30BAEje44DoHLPc/qCjLJLUk/tYZQXO/5bNQUSXuX3KnROGc226hj1ahnpaOdmbRBlvmslqopr/kPRzT7N3BNDVn7PU89tLH0WV6/AZ5xnvXJtbfVd5ZxjyQdJ5aqkOZ2S0NfdfzFkTeRhkzGbBSD7wmaR/a30d1R7xcpP+ROLGACo/Y2jsLz8JFy+2XmmmrT8ehn1svDNUt/Tytdjscstzv8FI9+8Oy6o50vqzA4bqM9D8eCtN3D/UHqKKEZ5Ulm9+gRDi55mq0cOZwnJCXTdjW0Pd/X6Hg/mbVfS9817qWW7MySWqJkP6tQ92F3GrJVd5QD7ilmT6niZVrvUYnTSlCkurtE676OeCPhzVv9ZqYMprtFNLXv4aglzre6zxcIG3a0J4HeSONG3AN7Yg894XF+OMPlN3VPuO+G79CZn+cJq+XO6jC8gRZrzZ4qMXromXi4P9kBx9BnteFvcAiu64rNKQT+Jp+ucQ7usYz9II6rxY2mmXE8H69c6CnNecc7DTHuc5CZz1ZyGumm3gatOsGzL5zLKJrb4NUxT7Dcuao47Z7973mazOplPtJOWxyn1Fai0XbMte+R2fceD1AP3HfDq1o1/rhDbHnnIk2EDdKRO4NN41zV20ov/QS6pOMcN04UtXJ6EkdekTK34zxxRzOOeM/8CbbWazJL8nF4z76ZdXhfbSEnVkkmPpLP5Yn3A2V82glr/Z56yqWEm7Ov8Dp0PI+C88ddXJHk5IEoe/LEkunyi2KKmTCkkuszs5gVrjdxjBHXF15m9SSaRuY6LrpHTHGrqtdHcX9NLD3AaLSF5zNxnAPH7np+ZxSO+4AdWQK89gz3KfVdThK5ZaNH9HM+xCyCr2mI8Z78pPi4suK+2gKniqV3CjShHK8GQ+MyPGOFI/G9leXa7CSzitNJjRyeU56t6XZi2cNQcTgbE2oeBd7fhXeEONH/PHWGc+xPz05EKo/0SI87PUfsHY8k8N4vXD/hNXKJkOAsvQM8f1fTJLO6Sq9M4I46P+QscX9pNjuMa0pd60SqSohVZ567lUoUA8Fzj1lkZJ8uhWZFZ2uscR2EVzFaQY84TkhyriTqN+JekO4nHLOLg/mNT4l7T3g1ia5FneAlWfKK8aYaG48lcak88tCuTKKYQ/Dx583W8unawxE2nCQqjLdVznh1ER6VRfKOCgcbfE9wmzTbbY3LnqtOdIhS2R4e4bx6LyoaN/Ppi4WHDK658JzvbB0Xnj/IkvF1lOXyUhOLWkA86rzLric+R9fgHIfjCbP+Ol5xEyXje5wfe55fTpccMJt16DmVNfJWh4TbslD12IZHyC7aO9xqcF3D8u8Hmd9jBUuawQ/GmUCpqjvQbFmkk8R8mbSLRjG4ZsajTrzzMZ7Um3OczGcD3+kVXJqfnG19TErpezJmO31+M0kB19pWuhuDWM92hrHOf/HhFBGNcyLhm37o9tfxbhTrn81n4t51kKkJiXQmnwL8pP7/F1V+UTrrwlCprVcS8Fe+8X3xSQC4L9/fM0nPX5QzveyJPpibMoN7VoeMjNWwuA+G8yaOKj6Zq2ClF+JAQZ71uOMdGrrfzadk5KFrVeN+HG3Cc524LzDmXY/qBEd9p/YmcsUxOFxz5eOMuwH1wPEsvMsOp63Gt+M9A1HwOFPS36AJz3pRr9bc71emFeRBb+KdAvjuzebVdLvqaGIX13bl03MZZ6cc3eFX9fcO/yMZHG3H7S+OtuM9O/2eOLI6luSbT+OdnZMzK3lB/Io4eEi4f4FTbDZLpNftZMKJLUlbkFO90PooPKI/l80saEcgSemtEF5H8+sJKs+e5yivdujMJOfc9btVT0noOfX4U5f7ax3HFSGFvgZHmWfxVFxb4T4L9+Idp1R4yrHNzg2ZnXpg5Yy7zXvHo0e8H342H4IjAV52I5PPmU7PAcfnGuHXmY+3c1Bf64FbmlnUDa/tvMuHWJmRcpwt9iTCnp0M0X8v03O+qzB4LgaPMma71/BKxVDNKfLVDLQnsRYeJ+laIEqNXl/Vhce1uIc+m/vR9ebhrSeyBPkkFvrNzFodk4hST5bNrP31/8GFz1iKUsOZqNqPz75r19jPikajEXwXIj2/+BPmN8gGbpvx7jXd5npBwrgbK5JHj3YpzFa6n2Uy9jxwP3MGp8psbTuO1unRQhL8yFHvaJRJkjOYLI5JHD4a/x53aCUz+66zseRs1WT/tlwjx5W99cRwtLMcnZl8J098MvCTLgK8P+lJJhetSR57e/nc8igd6/nGw8T7GfCatVqDWmOVZ+JxEo6h497TXQcyTbelfGGS3p25N8CrJnraRqo8cUNPBt4vOdvTMpurG+cWW5nCacU/sg/qCHE0S+9bcTLL2xpcunBEeDbXjtfdHSeX82kE/iQSSo8yTWhsN561JRk/g8+InJ1/iOe2nkRGPFGbKyX86Rlts50WeCVBFurHwXufzf3M1qDimtIOfrmnCqBAuitTxdzcHHq8LqjnOD7xyJe69yRzW8YYIIkMcXW3I2S21piJ8oeuqgw9pgbUtEsyiTXKKbNZdEzde86xjZdq6MPT5VxlEPtznLxtZWec7C3vAJ8THMWCZYqp7DBLxEvnShRutdIbm2iFPJt8923300Gd9C8FitoyWUorZwx62nvOyDippEqSWQhyD6a7l7twt24ijslkgY+4m5/uiWez9KGm6tz3A7GJ0kcWqlMZbSUFtjudgDuKkswJSE1HtqW7peZUsuNkmHre0oFZRfJ2v1/mH9bPNXIApwAA"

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
