# Direct integral group-ring verification of u_P in Z[P] (|P| = 256)
# Verified in GAP on 2027-01-02: all direct Z[P] checks returned TRUE.
F := FreeGroup("h", "a");
Q_fp := F / [F.1^16, F.2^16 * F.1^-8, F.2 * F.1 * F.2^-1 * F.1^-3];
f_iso := IsomorphismPcGroup(Q_fp);
P := Image(f_iso);
h := Image(f_iso, Q_fp.1);
a := Image(f_iso, Q_fp.2);
z := h^8;
ZP := GroupRing(Integers, P);
emb := Embedding(P, ZP);

# Explicit 16-term central unit u_P and its inverse u_P_inv in Z[P]
uP := -4*(One(ZP) + z^emb)
      + ((h^2)^emb + (h^6)^emb)*(One(ZP) - z^emb)
      + 3*((a^8)^emb)*(2*One(ZP) + z^emb)
      + 3*((h^4)^emb + (h^12)^emb)*(-(a^2)^emb + (a^6)^emb + (a^10)^emb - (a^14)^emb);

uP_inv := -4*(One(ZP) + z^emb)
          + ((h^2)^emb + (h^6)^emb)*(One(ZP) - z^emb)
          + 3*((z*a^8)^emb)*(2*One(ZP) + z^emb)
          - 3*((h^4)^emb + (h^12)^emb)*(-(a^2)^emb + (a^6)^emb + (a^10)^emb - (a^14)^emb);

uplus_coeffs := [-4, -3, 1, 3, 6, 3, 1, -3, -4, -3, -1, 3, 3, 3, -1, -3];
uplus_inv_coeffs := [-4, 3, 1, -3, 3, -3, 1, 3, -4, 3, -1, -3, 6, -3, -1, 3];
uplus := Sum([0..15], r -> uplus_coeffs[r+1] * ((h^r)^emb));
uplus_inv := Sum([0..15], r -> uplus_inv_coeffs[r+1] * ((h^r)^emb));

MyStar := function(elem)
    local cme, res, i;
    cme := CoefficientsAndMagmaElements(elem);
    res := Zero(ZP);
    for i in [1..Length(cme)/2] do
        res := res + cme[2*i] * ((cme[2*i-1]^-1)^emb);
    od;
    return res;
end;

IsDivBy3 := function(elem)
    local cme, i;
    cme := CoefficientsAndMagmaElements(elem);
    for i in [1..Length(cme)/2] do
        if cme[2*i] mod 3 <> 0 then return false; fi;
    od;
    return true;
end;

Print("1. |P| = ", Size(P), ", |Z(P)| = ", Size(Center(P)), "\n");
Print("2. uP * uP_inv = 1: ", uP * uP_inv = One(ZP), "\n");
Print("3. uP_inv * uP = 1: ", uP_inv * uP = One(ZP), "\n");
Print("4. uplus * uplus_inv = 1: ", uplus * uplus_inv = One(ZP), "\n");
Print("5. h * uP = uP * h: ", (h^emb) * uP = uP * (h^emb), "\n");
Print("6. a * uP = uP * a: ", (a^emb) * uP = uP * (a^emb), "\n");
Print("7. uP^* = z * uP: ", MyStar(uP) = (z^emb) * uP, "\n");
Print("8. uplus^* = z * uplus: ", MyStar(uplus) = (z^emb) * uplus, "\n");
Print("9. uP == uplus mod 3: ", IsDivBy3(uP - uplus), "\n");
Print("10. a*uplus*a^-1 == uplus mod 3: ", IsDivBy3((a^emb)*uplus*((a^-1)^emb) - uplus), "\n");
QUIT;

