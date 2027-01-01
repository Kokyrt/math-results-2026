# Standalone GAP 4.12 verification of the counterexample family to
# Kourovka Notebook Problem 20.28 and Theorem 1 of I. B. Gorshkov (2022).


VerifyCentralProduct := function(label, H, p, k)
    local Z, sylp, gens, z, pe, C, c, D, embH, embC, N, hom, G,
          csH, csG, invZH, invZG, derG;
    Z := Center(H);
    sylp := SylowSubgroup(Z, p);
    gens := IndependentGeneratorsOfAbelianGroup(sylp);
    z := gens[1];
    pe := Order(z);
    C := CyclicGroup(pe * p^k);
    c := GeneratorsOfGroup(C)[1];
    D := DirectProduct(H, C);
    embH := Embedding(D, 1);
    embC := Embedding(D, 2);
    N := Subgroup(D, [ Image(embH, z) * Image(embC, c^(-p^k)) ]);
    hom := NaturalHomomorphismByNormalSubgroup(D, N);
    G := Image(hom);
    csH := Set(List(ConjugacyClasses(H), Size));
    csG := Set(List(ConjugacyClasses(G), Size));
    invZH := AbelianInvariants(Z);
    invZG := AbelianInvariants(Center(G));
    derG := DerivedSubgroup(G);


    if csH <> csG then
        Error("FAIL: class size sets differ for ", label);
    fi;
    if Size(G) <> Size(H) * p^k then
        Error("FAIL: unexpected order for ", label);
    fi;
    if Size(derG) <> Size(H) then
        Error("FAIL: derived subgroup order mismatch for ", label);
    fi;
    if invZH = invZG then
        Error("FAIL: center invariants unexpectedly equal for ", label);
    fi;


    Print("PASS [", label, "]: |H|=", Size(H), ", |G|=", Size(G),
          ", cs(H)=cs(G) (count=", Length(csH), ")",
          ", Z(H)=", invZH, ", Z(G)=", invZG, "\n");
    return G;
end;


H_A5 := SL(2, 5);
G_A5 := VerifyCentralProduct("L=A5, H=SL(2,5), p=2, k=1", H_A5, 2, 1);
idG := IdSmallGroup(G_A5);
if idG <> [240, 93] then
    Error("FAIL: expected SmallGroup(240, 93), got ", idG);
fi;
df := DirectFactorsOfGroup(G_A5);
if Length(df) <> 1 then
    Error("FAIL: G_A5 is not directly indecomposable");
fi;
if IsomorphismGroups(G_A5, DirectProduct(H_A5, CyclicGroup(2))) <> fail then
    Error("FAIL: G_A5 unexpectedly isomorphic to SL(2,5) x C_2");
fi;
Print("  Minimal witness confirmed: IdSmallGroup(G) = ", idG,
      ", DirectFactors = ", List(df, Size),
      ", cs(G) = ", Set(List(ConjugacyClasses(G_A5), Size)),
      ", G !~= SL(2,5) x C_2.\n");


H_L27 := PerfectGroup(IsPermGroup, 336, 1);
VerifyCentralProduct("L=PSL(2,7), H=SL(2,7), p=2, k=1", H_L27, 2, 1);


H_A6 := PerfectGroup(IsPermGroup, 2160, 1);
VerifyCentralProduct("L=A6, H=6.A6, p=2, k=1", H_A6, 2, 1);
VerifyCentralProduct("L=A6, H=6.A6, p=3, k=1", H_A6, 3, 1);


H_A7 := PerfectGroup(IsPermGroup, 15120, 1);
VerifyCentralProduct("L=A7, H=6.A7, p=2, k=1", H_A7, 2, 1);


Print("ALL GAP VERIFICATIONS PASSED.\n");
QUIT;