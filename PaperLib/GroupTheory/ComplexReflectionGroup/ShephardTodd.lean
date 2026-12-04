module

public import Mathlib.NumberTheory.Divisors

/-!
# The Shephard–Todd Enumeration and Tabulated Invariants

This module formalizes the finite classification tables of Shephard and Todd (1954) and Orlik and
Solomon (1980) for irreducible primitive complex reflection groups:

1. **The $34$ primitive complex reflection group labels (`ShephardToddPrimitive`)**:
   explicit equivalence `ShephardToddPrimitive.equivFin34` with `Fin 34`, Shephard–Todd indices
   $4, \ldots, 37$, ranks $2 \le r \le 8$, group orders $|G|$, center orders $|Z(G)|$, and
   projective collineation orders $|G_{\mathrm{coll}}| = |G| / |Z(G)|$.
2. **Reflection-orbit numerology and cyclic abelianizations**:
   reflection-type multiplicity–order lists `ShephardToddPrimitive.reflectionType`, orbit-order
   lists `ShephardToddPrimitive.orbitOrders`, orbit counts $1 \le m \le 3$, primary reflection
   orders `ShephardToddPrimitive.primaryReflectionOrder`, divisor-count bounds
   `ShephardToddPrimitive.normalReflectionDivisorBound` ($\le 12$ with equality iff $G = G_{11}$),
   and the pairwise-coprime orbit-order test `ShephardToddPrimitive.hasCyclicAbelianization`
   excluding `{G5, G7, G9, G11, G13, G15, G28}`.
3. **Fundamental invariant degrees, exponents, and coexponents**:
   sorted degree tuples `ShephardToddPrimitive.degrees`, exponent tuples
   `ShephardToddPrimitive.exponents`, and coexponent tuples `ShephardToddPrimitive.coexponents`,
   monotonicity, `coexponents_zero`, center-order gcd identity, and the Chevalley–Shephard–Todd
   order law, Shephard–Todd reflection-count law, and Orlik–Solomon hyperplane-count law.
4. **Maximal primitive collineation representatives and imprimitive normal subgroups**:
   the $17$ maximal primitive labels `ShephardToddMaximalPrimitive` with surjective collineation
   projection `ShephardToddPrimitive.maximalRepresentative`, rank/collineation invariance, and
   unique determination by $(r, |M|)$, together with the $3$ full-rank imprimitive normal
   reflection subgroup labels `ImprimitiveNormalInPrimitive` ($G(4, 2, 2)$, $G(3, 3, 3)$,
   $G(2, 2, 4)$).

## Main declarations

- `ComplexReflectionGroup.ShephardToddPrimitive`, `ShephardToddPrimitive.equivFin34`: finite
  enumeration of $G_4, \ldots, G_{37}$ and explicit equivalence with `Fin 34`.
- `ShephardToddPrimitive.shephardToddIndex`, `ShephardToddPrimitive.rank`,
  `ShephardToddPrimitive.groupOrder`, `ShephardToddPrimitive.centerOrder`,
  `ShephardToddPrimitive.collineationOrder`: tabulated indices, ranks, and group/center/collineation
  orders.
- `ShephardToddPrimitive.reflectionType`, `ShephardToddPrimitive.orbitOrders`,
  `ShephardToddPrimitive.numOrbits`, `ShephardToddPrimitive.primaryReflectionOrder`,
  `ShephardToddPrimitive.normalReflectionDivisorBound`,
  `ShephardToddPrimitive.hasCyclicAbelianization`: reflection-orbit data, divisor-count bound, and
  cyclic-abelianization criterion.
- `ShephardToddPrimitive.degrees`, `ShephardToddPrimitive.exponents`,
  `ShephardToddPrimitive.coexponents`, `ShephardToddPrimitive.prod_degrees_eq_groupOrder`,
  `ShephardToddPrimitive.sum_exponents_eq_reflectionCount`,
  `ShephardToddPrimitive.sum_coexponents_eq_hyperplaneCount`: sorted invariant degrees, exponents,
  coexponents, and product/sum laws.
- `ComplexReflectionGroup.ShephardToddMaximalPrimitive`,
  `ShephardToddPrimitive.maximalRepresentative`,
  `ComplexReflectionGroup.ImprimitiveNormalInPrimitive`: maximal primitive representatives and
  full-rank imprimitive normal reflection subgroup labels.
-/

@[expose] public section

namespace ComplexReflectionGroup

section PrimitiveEnumeration

/-- Finite enumeration of the $34$ irreducible primitive complex reflection group labels
$G_4, \ldots, G_{37}$ in the Shephard–Todd classification. -/
inductive ShephardToddPrimitive : Type
  | G4 | G5 | G6 | G7 | G8 | G9 | G10 | G11 | G12 | G13 | G14 | G15
  | G16 | G17 | G18 | G19 | G20 | G21 | G22 | G23 | G24 | G25 | G26 | G27 | G28 | G29 | G30
  | G31 | G32 | G33 | G34 | G35 | G36 | G37
  deriving DecidableEq, Repr

namespace ShephardToddPrimitive

/-- Zero-based position in `Fin 34` of each Shephard–Todd primitive group label
$G_4, \ldots, G_{37}$. -/
def toFin34 : ShephardToddPrimitive → Fin 34
  | .G4 => 0 | .G5 => 1 | .G6 => 2 | .G7 => 3 | .G8 => 4 | .G9 => 5 | .G10 => 6 | .G11 => 7
  | .G12 => 8 | .G13 => 9 | .G14 => 10 | .G15 => 11 | .G16 => 12 | .G17 => 13 | .G18 => 14
  | .G19 => 15 | .G20 => 16 | .G21 => 17 | .G22 => 18 | .G23 => 19 | .G24 => 20 | .G25 => 21
  | .G26 => 22 | .G27 => 23 | .G28 => 24 | .G29 => 25 | .G30 => 26 | .G31 => 27 | .G32 => 28
  | .G33 => 29 | .G34 => 30 | .G35 => 31 | .G36 => 32 | .G37 => 33

/-- Inverse map from `Fin 34` to `ShephardToddPrimitive` sending $0, \ldots, 33$ to
$G_4, \ldots, G_{37}$. -/
def ofFin34 (i : Fin 34) : ShephardToddPrimitive :=
  match i.val with
  | 0 => .G4 | 1 => .G5 | 2 => .G6 | 3 => .G7 | 4 => .G8 | 5 => .G9 | 6 => .G10 | 7 => .G11
  | 8 => .G12 | 9 => .G13 | 10 => .G14 | 11 => .G15 | 12 => .G16 | 13 => .G17 | 14 => .G18
  | 15 => .G19 | 16 => .G20 | 17 => .G21 | 18 => .G22 | 19 => .G23 | 20 => .G24 | 21 => .G25
  | 22 => .G26 | 23 => .G27 | 24 => .G28 | 25 => .G29 | 26 => .G30 | 27 => .G31 | 28 => .G32
  | 29 => .G33 | 30 => .G34 | 31 => .G35 | 32 => .G36 | _ => .G37

/-- Explicit bijection between `ShephardToddPrimitive` and `Fin 34`. -/
@[instance_reducible]
def equivFin34 : ShephardToddPrimitive ≃ Fin 34 where
  toFun := toFin34
  invFun := ofFin34
  left_inv G := by cases G <;> rfl
  right_inv := by decide

@[simp, grind =]
lemma equivFin34_apply (G : ShephardToddPrimitive) : equivFin34 G = G.toFin34 := rfl

@[simp, grind =]
lemma equivFin34_symm_apply (i : Fin 34) : equivFin34.symm i = ofFin34 i := rfl

@[simp, grind =]
theorem ofFin34_toFin34 (G : ShephardToddPrimitive) : ofFin34 G.toFin34 = G :=
  equivFin34.left_inv G

@[simp, grind =]
theorem toFin34_ofFin34 (i : Fin 34) : (ofFin34 i).toFin34 = i :=
  equivFin34.right_inv i

/-- Explicit `Fintype` instance on `ShephardToddPrimitive` induced by `equivFin34`. -/
@[instance_reducible]
instance instFintype : Fintype ShephardToddPrimitive :=
  Fintype.ofEquiv (Fin 34) equivFin34.symm

/-- Default witness `G4` inhabiting `ShephardToddPrimitive`. -/
instance instInhabited : Inhabited ShephardToddPrimitive := ⟨.G4⟩

/-- Nontriviality of `ShephardToddPrimitive`, witnessed by `G4 ≠ G5`. -/
instance instNontrivial : Nontrivial ShephardToddPrimitive := ⟨⟨.G4, .G5, by decide⟩⟩

/-- There are $34$ irreducible primitive complex reflection group labels in the Shephard–Todd
classification. -/
@[simp]
theorem card : Fintype.card ShephardToddPrimitive = 34 := rfl

/-- The Shephard–Todd index $n \in \{4, \ldots, 37\}$ of a primitive group label $G_n$. -/
def shephardToddIndex : ShephardToddPrimitive → ℕ
  | .G4 => 4 | .G5 => 5 | .G6 => 6 | .G7 => 7 | .G8 => 8 | .G9 => 9 | .G10 => 10 | .G11 => 11
  | .G12 => 12 | .G13 => 13 | .G14 => 14 | .G15 => 15 | .G16 => 16 | .G17 => 17 | .G18 => 18
  | .G19 => 19 | .G20 => 20 | .G21 => 21 | .G22 => 22 | .G23 => 23 | .G24 => 24 | .G25 => 25
  | .G26 => 26 | .G27 => 27 | .G28 => 28 | .G29 => 29 | .G30 => 30 | .G31 => 31 | .G32 => 32
  | .G33 => 33 | .G34 => 34 | .G35 => 35 | .G36 => 36 | .G37 => 37

/-- The Shephard–Todd index of $G$ equals its zero-based position `G.toFin34` shifted by $4$. -/
@[simp, grind =]
theorem shephardToddIndex_eq_add_four (G : ShephardToddPrimitive) :
    G.shephardToddIndex = G.toFin34.val + 4 := by
  cases G <;> rfl

/-- The Shephard–Todd index of $G$ equals `(equivFin34 G).val + 4`. -/
theorem shephardToddIndex_eq_val_equivFin34_add_four (G : ShephardToddPrimitive) :
    G.shephardToddIndex = (equivFin34 G).val + 4 :=
  G.shephardToddIndex_eq_add_four

/-- Every primitive Shephard–Todd index is at least $4$. -/
theorem four_le_shephardToddIndex (G : ShephardToddPrimitive) : 4 ≤ G.shephardToddIndex := by
  cases G <;> decide

/-- Every primitive Shephard–Todd index is at most $37$. -/
theorem shephardToddIndex_le_thirtySeven (G : ShephardToddPrimitive) :
    G.shephardToddIndex ≤ 37 := by
  cases G <;> decide

/-- The Shephard–Todd index uniquely identifies each primitive complex reflection group label. -/
theorem shephardToddIndex_injective : Function.Injective shephardToddIndex := by
  intro G₁ G₂ h
  rw [shephardToddIndex_eq_val_equivFin34_add_four,
    shephardToddIndex_eq_val_equivFin34_add_four] at h
  exact equivFin34.injective (Fin.ext (Nat.add_right_cancel h))

end ShephardToddPrimitive

end PrimitiveEnumeration

section PrimitiveInvariants

namespace ShephardToddPrimitive

/-- Tabulated rank $r \in \{2, \ldots, 8\}$ of each of the $34$ Shephard–Todd primitive complex
reflection group labels $G_4, \ldots, G_{37}$. -/
def rank : ShephardToddPrimitive → ℕ
  | .G4 | .G5 | .G6 | .G7 | .G8 | .G9 | .G10 | .G11 | .G12 | .G13 | .G14 | .G15
  | .G16 | .G17 | .G18 | .G19 | .G20 | .G21 | .G22 => 2
  | .G23 | .G24 | .G25 | .G26 | .G27 => 3
  | .G28 | .G29 | .G30 | .G31 | .G32 => 4
  | .G33 => 5 | .G34 | .G35 => 6 | .G36 => 7 | .G37 => 8

lemma rank_def (G : ShephardToddPrimitive) :
    G.rank =
      match G with
      | .G4 | .G5 | .G6 | .G7 | .G8 | .G9 | .G10 | .G11 | .G12 | .G13 | .G14 | .G15
      | .G16 | .G17 | .G18 | .G19 | .G20 | .G21 | .G22 => 2
      | .G23 | .G24 | .G25 | .G26 | .G27 => 3
      | .G28 | .G29 | .G30 | .G31 | .G32 => 4
      | .G33 => 5 | .G34 | .G35 => 6 | .G36 => 7 | .G37 => 8 :=
  rfl

/-- Every Shephard–Todd primitive group label has rank at least $2$. -/
theorem two_le_rank (G : ShephardToddPrimitive) : 2 ≤ G.rank := by cases G <;> decide

/-- Every Shephard–Todd primitive group label has rank at most $8$. -/
theorem rank_le_eight (G : ShephardToddPrimitive) : G.rank ≤ 8 := by cases G <;> decide

/-- Every Shephard–Todd primitive group label has strictly positive rank. -/
theorem rank_pos (G : ShephardToddPrimitive) : 0 < G.rank :=
  Nat.lt_of_lt_of_le Nat.zero_lt_two G.two_le_rank

@[simp]
theorem rank_ne_zero (G : ShephardToddPrimitive) : G.rank ≠ 0 := G.rank_pos.ne'

/-- Tabulated group order $|G|$ of each of the $34$ Shephard–Todd primitive complex reflection
group labels $G_4, \ldots, G_{37}$. -/
def groupOrder : ShephardToddPrimitive → ℕ
  | .G4 => 24 | .G5 => 72 | .G6 => 48 | .G7 => 144 | .G8 => 96 | .G9 => 192 | .G10 => 288
  | .G11 => 576 | .G12 => 48 | .G13 => 96 | .G14 => 144 | .G15 => 288 | .G16 => 600 | .G17 => 1200
  | .G18 => 1800 | .G19 => 3600 | .G20 => 360 | .G21 => 720 | .G22 => 240 | .G23 => 120
  | .G24 => 336 | .G25 => 648 | .G26 => 1296 | .G27 => 2160 | .G28 => 1152 | .G29 => 7680
  | .G30 => 14400 | .G31 => 46080 | .G32 => 155520 | .G33 => 51840 | .G34 => 39191040
  | .G35 => 51840 | .G36 => 2903040 | .G37 => 696729600

/-- Tabulated center order $|Z(G)|$ of each of the $34$ Shephard–Todd primitive complex reflection
group labels $G_4, \ldots, G_{37}$. -/
def centerOrder : ShephardToddPrimitive → ℕ
  | .G4 => 2 | .G5 => 6 | .G6 => 4 | .G7 => 12 | .G8 => 4 | .G9 => 8 | .G10 => 12 | .G11 => 24
  | .G12 => 2 | .G13 => 4 | .G14 => 6 | .G15 => 12 | .G16 => 10 | .G17 => 20 | .G18 => 30
  | .G19 => 60 | .G20 => 6 | .G21 => 12 | .G22 => 4 | .G23 => 2 | .G24 => 2 | .G25 => 3
  | .G26 => 6 | .G27 => 6 | .G28 => 2 | .G29 => 4 | .G30 => 2 | .G31 => 4 | .G32 => 6
  | .G33 => 2 | .G34 => 6 | .G35 => 1 | .G36 => 2 | .G37 => 2

/-- Tabulated projective collineation order $|G_{\mathrm{coll}}|$ of each of the $34$
Shephard–Todd primitive complex reflection group labels $G_4, \ldots, G_{37}$. -/
def collineationOrder : ShephardToddPrimitive → ℕ
  | .G4 | .G5 | .G6 | .G7 => 12 | .G8 | .G9 | .G10 | .G11 | .G12 | .G13 | .G14 | .G15 => 24
  | .G16 | .G17 | .G18 | .G19 | .G20 | .G21 | .G22 => 60
  | .G23 => 60 | .G24 => 168 | .G25 | .G26 => 216 | .G27 => 360
  | .G28 => 576 | .G29 => 1920 | .G30 => 7200 | .G31 => 11520 | .G32 => 25920
  | .G33 => 25920 | .G34 => 6531840 | .G35 => 51840 | .G36 => 1451520 | .G37 => 348364800

/-- Every Shephard–Todd primitive group label has strictly positive center order. -/
theorem centerOrder_pos (G : ShephardToddPrimitive) : 0 < G.centerOrder := by cases G <;> decide

@[simp]
theorem centerOrder_ne_zero (G : ShephardToddPrimitive) : G.centerOrder ≠ 0 := G.centerOrder_pos.ne'

/-- Every Shephard–Todd primitive group label has strictly positive collineation order. -/
theorem collineationOrder_pos (G : ShephardToddPrimitive) : 0 < G.collineationOrder := by
  cases G <;> decide

@[simp]
theorem collineationOrder_ne_zero (G : ShephardToddPrimitive) : G.collineationOrder ≠ 0 :=
  G.collineationOrder_pos.ne'

/-- Every Shephard–Todd primitive group label has strictly positive group order. -/
theorem groupOrder_pos (G : ShephardToddPrimitive) : 0 < G.groupOrder := by cases G <;> decide

@[simp]
theorem groupOrder_ne_zero (G : ShephardToddPrimitive) : G.groupOrder ≠ 0 := G.groupOrder_pos.ne'

/-- For every Shephard–Todd primitive group label $G$,
$|G_{\mathrm{coll}}| \cdot |Z(G)| = |G|$. -/
@[simp, grind =]
theorem collineationOrder_mul_centerOrder (G : ShephardToddPrimitive) :
    G.collineationOrder * G.centerOrder = G.groupOrder := by
  cases G <;> rfl

/-- Multiplicative factorization $|G| = |G_{\mathrm{coll}}| \cdot |Z(G)|$. -/
theorem groupOrder_eq_collineationOrder_mul_centerOrder (G : ShephardToddPrimitive) :
    G.groupOrder = G.collineationOrder * G.centerOrder :=
  G.collineationOrder_mul_centerOrder.symm

/-- For every Shephard–Todd primitive group label $G$, $|Z(G)|$ divides $|G|$ exactly. -/
theorem centerOrder_dvd_groupOrder (G : ShephardToddPrimitive) :
    G.centerOrder ∣ G.groupOrder :=
  ⟨G.collineationOrder, G.collineationOrder_mul_centerOrder.symm.trans (mul_comm _ _)⟩

/-- For every Shephard–Todd primitive group label $G$, $|G_{\mathrm{coll}}| = |G| / |Z(G)|$ as an
exact natural-number quotient (guarded by `0 < G.centerOrder` and `G.centerOrder ∣ G.groupOrder`).
-/
theorem collineationOrder_eq_div (G : ShephardToddPrimitive) :
    G.collineationOrder = G.groupOrder / G.centerOrder := by
  rw [← G.collineationOrder_mul_centerOrder,
    Nat.mul_div_cancel G.collineationOrder G.centerOrder_pos]

@[simp, grind =]
theorem groupOrder_div_centerOrder (G : ShephardToddPrimitive) :
    G.groupOrder / G.centerOrder = G.collineationOrder :=
  G.collineationOrder_eq_div.symm

@[simp, grind =]
theorem groupOrder_mod_centerOrder (G : ShephardToddPrimitive) :
    G.groupOrder % G.centerOrder = 0 :=
  Nat.mod_eq_zero_of_dvd G.centerOrder_dvd_groupOrder

/-- Tabulated reflection type $[(n_1, k_1), \ldots, (n_m, k_m)]$ representing $n_j$ conjugate
cyclic root-reflection subgroups of order $k_j$ ($1 \le j \le m$) for each primitive group label
$G_4, \ldots, G_{37}$. -/
def reflectionType : ShephardToddPrimitive → List (ℕ × ℕ)
  | .G4 => [(4, 3)] | .G5 => [(4, 3), (4, 3)] | .G6 => [(6, 2), (4, 3)]
  | .G7 => [(6, 2), (4, 3), (4, 3)] | .G8 => [(6, 4)] | .G9 => [(12, 2), (6, 4)]
  | .G10 => [(6, 4), (8, 3)] | .G11 => [(12, 2), (6, 4), (8, 3)] | .G12 => [(12, 2)]
  | .G13 => [(12, 2), (6, 2)] | .G14 => [(12, 2), (8, 3)] | .G15 => [(12, 2), (6, 2), (8, 3)]
  | .G16 => [(12, 5)] | .G17 => [(30, 2), (12, 5)] | .G18 => [(20, 3), (12, 5)]
  | .G19 => [(30, 2), (20, 3), (12, 5)] | .G20 => [(20, 3)] | .G21 => [(30, 2), (20, 3)]
  | .G22 => [(30, 2)] | .G23 => [(15, 2)] | .G24 => [(21, 2)] | .G25 => [(12, 3)]
  | .G26 => [(9, 2), (12, 3)] | .G27 => [(45, 2)] | .G28 => [(12, 2), (12, 2)]
  | .G29 => [(40, 2)] | .G30 => [(60, 2)] | .G31 => [(60, 2)] | .G32 => [(40, 3)]
  | .G33 => [(45, 2)] | .G34 => [(126, 2)] | .G35 => [(36, 2)] | .G36 => [(63, 2)]
  | .G37 => [(120, 2)]

/-- List of tabulated root-reflection subgroup orders $[k_1, \ldots, k_m]$ of a primitive group
label $G$. -/
def orbitOrders (G : ShephardToddPrimitive) : List ℕ := G.reflectionType.map Prod.snd

lemma orbitOrders_def (G : ShephardToddPrimitive) :
    G.orbitOrders = G.reflectionType.map Prod.snd := rfl

/-- Tabulated number of conjugacy orbits of reflecting hyperplanes of $G$. -/
def numOrbits (G : ShephardToddPrimitive) : ℕ := G.reflectionType.length

lemma numOrbits_def (G : ShephardToddPrimitive) : G.numOrbits = G.reflectionType.length := rfl

@[simp, grind =]
theorem length_reflectionType (G : ShephardToddPrimitive) :
    G.reflectionType.length = G.numOrbits := rfl

@[simp, grind =]
theorem length_orbitOrders (G : ShephardToddPrimitive) :
    G.orbitOrders.length = G.numOrbits := by simp [orbitOrders_def]

/-- Every Shephard–Todd primitive group label has at least $1$ reflection orbit. -/
theorem one_le_numOrbits (G : ShephardToddPrimitive) : 1 ≤ G.numOrbits := by cases G <;> decide

/-- Every Shephard–Todd primitive group label has at most $3$ reflection orbits. -/
theorem numOrbits_le_three (G : ShephardToddPrimitive) : G.numOrbits ≤ 3 := by cases G <;> decide

@[simp]
theorem reflectionType_ne_nil (G : ShephardToddPrimitive) : G.reflectionType ≠ [] :=
  List.ne_nil_of_length_pos G.one_le_numOrbits

@[simp]
theorem orbitOrders_ne_nil (G : ShephardToddPrimitive) : G.orbitOrders ≠ [] :=
  List.ne_nil_of_length_pos (G.length_orbitOrders.symm ▸ G.one_le_numOrbits)

/-- Every reflection-orbit entry $(n_j, k_j)$ in `G.reflectionType` has $n_j \ge 1$. -/
theorem one_le_fst_of_mem_reflectionType (G : ShephardToddPrimitive) {p : ℕ × ℕ}
    (hp : p ∈ G.reflectionType) : 1 ≤ p.1 := by
  revert p hp; cases G <;> decide

/-- Every reflection-orbit entry $(n_j, k_j)$ in `G.reflectionType` has reflection order
$k_j \ge 2$. -/
theorem two_le_snd_of_mem_reflectionType (G : ShephardToddPrimitive) {p : ℕ × ℕ}
    (hp : p ∈ G.reflectionType) : 2 ≤ p.2 := by
  revert p hp; cases G <;> decide

/-- Primary reflection order $k_1 \ge 2$ of each primitive group label $G_4, \ldots, G_{37}$,
equal to the first entry of `G.orbitOrders`. -/
def primaryReflectionOrder : ShephardToddPrimitive → ℕ
  | .G4 | .G5 | .G18 | .G20 | .G25 | .G32 => 3
  | .G8 | .G10 => 4
  | .G16 => 5
  | _ => 2

lemma primaryReflectionOrder_def (G : ShephardToddPrimitive) :
    G.primaryReflectionOrder =
      match G with
      | .G4 | .G5 | .G18 | .G20 | .G25 | .G32 => 3
      | .G8 | .G10 => 4
      | .G16 => 5
      | _ => 2 := rfl

/-- For every Shephard–Todd primitive group label $G$, the head of `G.orbitOrders` is
`some G.primaryReflectionOrder`. -/
@[simp, grind =]
theorem head?_orbitOrders (G : ShephardToddPrimitive) :
    G.orbitOrders.head? = some G.primaryReflectionOrder := by cases G <;> rfl

/-- Every Shephard–Todd primitive group label has primary reflection order at least $2$. -/
theorem two_le_primaryReflectionOrder (G : ShephardToddPrimitive) :
    2 ≤ G.primaryReflectionOrder := by cases G <;> decide

/-- Every Shephard–Todd primitive group label has primary reflection order at most $5$. -/
theorem primaryReflectionOrder_le_five (G : ShephardToddPrimitive) :
    G.primaryReflectionOrder ≤ 5 := by cases G <;> decide

/-- Every reflection-orbit order $k \in G.\mathrm{orbitOrders}$ is at least $2$. -/
theorem two_le_of_mem_orbitOrders (G : ShephardToddPrimitive) {k : ℕ}
    (hk : k ∈ G.orbitOrders) : 2 ≤ k := by
  revert k hk; cases G <;> decide

/-- Divisor-count product $\prod_{j=1}^m \sigma_0(k_j)$ over the reflection-orbit orders of $G$,
bounding the number of normal reflection subgroups of $G$. -/
def normalReflectionDivisorBound (G : ShephardToddPrimitive) : ℕ :=
  (G.orbitOrders.map fun k ↦ (Nat.divisors k).card).prod

lemma normalReflectionDivisorBound_def (G : ShephardToddPrimitive) :
    G.normalReflectionDivisorBound =
      (G.orbitOrders.map fun k ↦ (Nat.divisors k).card).prod := rfl

/-- Every primitive group label has divisor-count product at least $2$. -/
theorem two_le_normalReflectionDivisorBound (G : ShephardToddPrimitive) :
    2 ≤ G.normalReflectionDivisorBound := by cases G <;> decide

/-- Across all $34$ primitive group labels, the divisor-count product
$\prod_{j=1}^m \sigma_0(k_j)$ is at most $12$. -/
theorem normalReflectionDivisorBound_le_twelve (G : ShephardToddPrimitive) :
    G.normalReflectionDivisorBound ≤ 12 := by cases G <;> decide

/-- Among all $34$ primitive group labels $G_4, \ldots, G_{37}$, the divisor-count product
$\prod_{j=1}^m \sigma_0(k_j)$ equals $12$ if and only if $G = G_{11}$. -/
@[simp, grind =]
theorem normalReflectionDivisorBound_eq_twelve_iff (G : ShephardToddPrimitive) :
    G.normalReflectionDivisorBound = 12 ↔ G = .G11 := by cases G <;> decide

/-- Boolean test whether the reflection-orbit orders $[k_1, \ldots, k_m]$ of $G$ are pairwise
coprime ($\prod_{j=1}^m k_j = \mathrm{lcm}_{1 \le j \le m}(k_j)$), characterizing cyclicity of
the abelianization $G^{\mathrm{ab}}$. -/
def hasCyclicAbelianization (G : ShephardToddPrimitive) : Bool :=
  decide (G.orbitOrders.prod = G.orbitOrders.foldr Nat.lcm 1)

lemma hasCyclicAbelianization_def (G : ShephardToddPrimitive) :
    G.hasCyclicAbelianization =
      decide (G.orbitOrders.prod = G.orbitOrders.foldr Nat.lcm 1) := rfl

/-- `hasCyclicAbelianization` holds iff the orbit-order product equals the orbit-order lcm. -/
@[simp, grind =]
theorem hasCyclicAbelianization_iff (G : ShephardToddPrimitive) :
    G.hasCyclicAbelianization = true ↔
      G.orbitOrders.prod = G.orbitOrders.foldr Nat.lcm 1 :=
  decide_eq_true_iff

/-- Among all $34$ primitive complex reflection group labels $G_4, \ldots, G_{37}$, exactly seven
fail the cyclic-abelianization test: $G_5, G_7, G_9, G_{11}, G_{13}, G_{15}, G_{28}$. -/
theorem not_hasCyclicAbelianization_iff (G : ShephardToddPrimitive) :
    G.hasCyclicAbelianization = false ↔
      G ∈ ({.G5, .G7, .G9, .G11, .G13, .G15, .G28} : Finset ShephardToddPrimitive) := by
  cases G <;> decide

/-- Characterization of the $27$ primitive complex reflection group labels having cyclic
abelianization. -/
theorem hasCyclicAbelianization_eq_true_iff_not_mem (G : ShephardToddPrimitive) :
    G.hasCyclicAbelianization = true ↔
      G ∉ ({.G5, .G7, .G9, .G11, .G13, .G15, .G28} : Finset ShephardToddPrimitive) := by
  cases G <;> decide

/-- Exactly $27$ of the $34$ primitive group labels satisfy `hasCyclicAbelianization`. -/
theorem card_filter_hasCyclicAbelianization :
    (Finset.univ.filter fun G : ShephardToddPrimitive ↦ G.hasCyclicAbelianization).card = 27 := by
  decide

end ShephardToddPrimitive

end PrimitiveInvariants

section DegreesExponentsCoexponents

namespace ShephardToddPrimitive

/-- Tabulated nondecreasing list $[d_1, \ldots, d_r]$ of fundamental polynomial invariant degrees
of each Shephard–Todd primitive group label $G_4, \ldots, G_{37}$. -/
def degreeList : ShephardToddPrimitive → List ℕ
  | .G4 => [4, 6] | .G5 => [6, 12] | .G6 => [4, 12] | .G7 => [12, 12] | .G8 => [8, 12]
  | .G9 => [8, 24] | .G10 => [12, 24] | .G11 => [24, 24] | .G12 => [6, 8] | .G13 => [8, 12]
  | .G14 => [6, 24] | .G15 => [12, 24] | .G16 => [20, 30] | .G17 => [20, 60] | .G18 => [30, 60]
  | .G19 => [60, 60] | .G20 => [12, 30] | .G21 => [12, 60] | .G22 => [12, 20]
  | .G23 => [2, 6, 10] | .G24 => [4, 6, 14] | .G25 => [6, 9, 12] | .G26 => [6, 12, 18]
  | .G27 => [6, 12, 30] | .G28 => [2, 6, 8, 12] | .G29 => [4, 8, 12, 20]
  | .G30 => [2, 12, 20, 30] | .G31 => [8, 12, 20, 24] | .G32 => [12, 18, 24, 30]
  | .G33 => [4, 6, 10, 12, 18] | .G34 => [6, 12, 18, 24, 30, 42]
  | .G35 => [2, 5, 6, 8, 9, 12] | .G36 => [2, 6, 8, 10, 12, 14, 18]
  | .G37 => [2, 8, 12, 14, 18, 20, 24, 30]

/-- Tabulated nondecreasing list $[e^*_1, \ldots, e^*_r]$ of Orlik–Solomon coexponents of each
Shephard–Todd primitive group label $G_4, \ldots, G_{37}$. -/
def coexponentList : ShephardToddPrimitive → List ℕ
  | .G4 => [1, 3] | .G5 => [1, 7] | .G6 => [1, 9] | .G7 => [1, 13] | .G8 => [1, 5]
  | .G9 => [1, 17] | .G10 => [1, 13] | .G11 => [1, 25] | .G12 => [1, 11] | .G13 => [1, 17]
  | .G14 => [1, 19] | .G15 => [1, 25] | .G16 => [1, 11] | .G17 => [1, 41] | .G18 => [1, 31]
  | .G19 => [1, 61] | .G20 => [1, 19] | .G21 => [1, 49] | .G22 => [1, 29]
  | .G23 => [1, 5, 9] | .G24 => [1, 9, 11] | .G25 => [1, 4, 7] | .G26 => [1, 7, 13]
  | .G27 => [1, 19, 25] | .G28 => [1, 5, 7, 11] | .G29 => [1, 9, 13, 17]
  | .G30 => [1, 11, 19, 29] | .G31 => [1, 13, 17, 29] | .G32 => [1, 7, 13, 19]
  | .G33 => [1, 7, 9, 13, 15] | .G34 => [1, 13, 19, 25, 31, 37]
  | .G35 => [1, 4, 5, 7, 8, 11] | .G36 => [1, 5, 7, 9, 11, 13, 17]
  | .G37 => [1, 7, 11, 13, 17, 19, 23, 29]

@[simp, grind =]
theorem length_degreeList (G : ShephardToddPrimitive) : G.degreeList.length = G.rank := by
  cases G <;> rfl

@[simp, grind =]
theorem length_coexponentList (G : ShephardToddPrimitive) :
    G.coexponentList.length = G.rank := by cases G <;> rfl

/-- For every Shephard–Todd primitive group label $G$, the greatest common divisor of its
fundamental invariant degrees equals its center order $|Z(G)|$. -/
@[simp, grind =]
theorem foldr_gcd_degreeList_eq_centerOrder (G : ShephardToddPrimitive) :
    G.degreeList.foldr Nat.gcd 0 = G.centerOrder := by cases G <;> decide

/-- Sorted fundamental invariant degrees $d_i$ (`i : Fin G.rank`) of a primitive group label $G$.
-/
def degrees (G : ShephardToddPrimitive) (i : Fin G.rank) : ℕ :=
  G.degreeList.get (i.cast G.length_degreeList.symm)

lemma degrees_def (G : ShephardToddPrimitive) :
    G.degrees = fun i ↦ G.degreeList.get (i.cast G.length_degreeList.symm) := rfl

lemma degrees_apply (G : ShephardToddPrimitive) (i : Fin G.rank) :
    G.degrees i = G.degreeList.get (i.cast G.length_degreeList.symm) := rfl

/-- Every fundamental invariant degree $d_i$ of a primitive group label $G$ is at least $2$. -/
theorem two_le_degrees (G : ShephardToddPrimitive) (i : Fin G.rank) : 2 ≤ G.degrees i := by
  revert i; cases G <;> decide

/-- Every fundamental invariant degree $d_i$ of a primitive group label $G$ is at least $1$. -/
theorem one_le_degrees (G : ShephardToddPrimitive) (i : Fin G.rank) : 1 ≤ G.degrees i :=
  Nat.le_trans (by decide : 1 ≤ 2) (G.two_le_degrees i)

/-- The fundamental invariant degree tuple `G.degrees` is nondecreasing. -/
theorem degrees_mono (G : ShephardToddPrimitive) : Monotone G.degrees := by
  intro i j hij; revert i j hij; cases G <;> decide

/-- Sorted exponents $e_i = d_i - 1$ (`i : Fin G.rank`) of a primitive group label $G$. -/
def exponents (G : ShephardToddPrimitive) (i : Fin G.rank) : ℕ := G.degrees i - 1

lemma exponents_def (G : ShephardToddPrimitive) : G.exponents = fun i ↦ G.degrees i - 1 := rfl

lemma exponents_apply (G : ShephardToddPrimitive) (i : Fin G.rank) :
    G.exponents i = G.degrees i - 1 := rfl

/-- Because $1 \le d_i$, each exponent $e_i = d_i - 1$ satisfies $e_i + 1 = d_i$ without
truncation. -/
@[simp, grind =]
theorem exponents_add_one (G : ShephardToddPrimitive) (i : Fin G.rank) :
    G.exponents i + 1 = G.degrees i :=
  Nat.sub_add_cancel (G.one_le_degrees i)

/-- Every exponent $e_i$ of a primitive group label $G$ is at least $1$. -/
theorem one_le_exponents (G : ShephardToddPrimitive) (i : Fin G.rank) : 1 ≤ G.exponents i := by
  have h := G.two_le_degrees i; rw [exponents_apply]; omega

/-- The exponent tuple `G.exponents` is nondecreasing. -/
theorem exponents_mono (G : ShephardToddPrimitive) : Monotone G.exponents :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (G.degrees_mono hij) 1

/-- Sorted Orlik–Solomon coexponents $e^*_i$ (`i : Fin G.rank`) of a primitive group label $G$. -/
def coexponents (G : ShephardToddPrimitive) (i : Fin G.rank) : ℕ :=
  G.coexponentList.get (i.cast G.length_coexponentList.symm)

lemma coexponents_def (G : ShephardToddPrimitive) :
    G.coexponents = fun i ↦ G.coexponentList.get (i.cast G.length_coexponentList.symm) := rfl

lemma coexponents_apply (G : ShephardToddPrimitive) (i : Fin G.rank) :
    G.coexponents i = G.coexponentList.get (i.cast G.length_coexponentList.symm) := rfl

/-- Every coexponent $e^*_i$ of a primitive group label $G$ is at least $1$. -/
theorem one_le_coexponents (G : ShephardToddPrimitive) (i : Fin G.rank) :
    1 ≤ G.coexponents i := by revert i; cases G <;> decide

/-- The coexponent tuple `G.coexponents` is nondecreasing. -/
theorem coexponents_mono (G : ShephardToddPrimitive) : Monotone G.coexponents := by
  intro i j hij; revert i j hij; cases G <;> decide

/-- Every primitive complex reflection group label has smallest coexponent $e^*_0 = 1$,
reflecting irreducibility of its defining representation. -/
@[simp, grind =]
theorem coexponents_zero (G : ShephardToddPrimitive) :
    G.coexponents ⟨0, G.rank_pos⟩ = 1 := by cases G <;> decide

/-- Chevalley–Shephard–Todd order law across all $34$ primitive complex reflection group labels:
$\prod_{i=0}^{r-1} d_i = |G|$. -/
@[simp, grind =]
theorem prod_degrees_eq_groupOrder (G : ShephardToddPrimitive) :
    (∏ i : Fin G.rank, G.degrees i) = G.groupOrder := by cases G <;> decide

/-- Shephard–Todd reflection-count law across all $34$ primitive complex reflection group labels:
$\sum_{i=0}^{r-1} e_i = \sum_{(n_j, k_j)} n_j (k_j - 1)$, where $k_j \ge 2$ for every entry of
`G.reflectionType`. -/
theorem sum_exponents_eq_reflectionCount (G : ShephardToddPrimitive) :
    (∑ i : Fin G.rank, G.exponents i) = (G.reflectionType.map fun p ↦ p.1 * (p.2 - 1)).sum := by
  cases G <;> decide

/-- Orlik–Solomon hyperplane-count law across all $34$ primitive complex reflection group labels:
$\sum_{i=0}^{r-1} e^*_i = \sum_{(n_j, k_j)} n_j$. -/
theorem sum_coexponents_eq_hyperplaneCount (G : ShephardToddPrimitive) :
    (∑ i : Fin G.rank, G.coexponents i) = (G.reflectionType.map Prod.fst).sum := by
  cases G <;> decide

end ShephardToddPrimitive

end DegreesExponentsCoexponents

section MaximalAndImprimitiveLabels

/-- Finite enumeration of the $17$ maximal primitive complex reflection group labels
$G_7, G_{11}, G_{19}, G_{23}, G_{24}, G_{26}, \ldots, G_{37}$ representing the $17$ projective
collineation classes in the Shephard–Todd table. -/
inductive ShephardToddMaximalPrimitive : Type
  | G7 | G11 | G19 | G23 | G24 | G26 | G27 | G28 | G29 | G30
  | G31 | G32 | G33 | G34 | G35 | G36 | G37
  deriving DecidableEq, Repr

namespace ShephardToddMaximalPrimitive

/-- Zero-based position in `Fin 17` of each maximal primitive group label. -/
def toFin17 : ShephardToddMaximalPrimitive → Fin 17
  | .G7 => 0 | .G11 => 1 | .G19 => 2 | .G23 => 3 | .G24 => 4 | .G26 => 5 | .G27 => 6 | .G28 => 7
  | .G29 => 8 | .G30 => 9 | .G31 => 10 | .G32 => 11 | .G33 => 12 | .G34 => 13 | .G35 => 14
  | .G36 => 15 | .G37 => 16

/-- Inverse map from `Fin 17` to `ShephardToddMaximalPrimitive` sending $0, \ldots, 16$ to the
$17$ maximal primitive group labels. -/
def ofFin17 (i : Fin 17) : ShephardToddMaximalPrimitive :=
  match i.val with
  | 0 => .G7 | 1 => .G11 | 2 => .G19 | 3 => .G23 | 4 => .G24 | 5 => .G26 | 6 => .G27 | 7 => .G28
  | 8 => .G29 | 9 => .G30 | 10 => .G31 | 11 => .G32 | 12 => .G33 | 13 => .G34 | 14 => .G35
  | 15 => .G36 | _ => .G37

/-- Explicit bijection between `ShephardToddMaximalPrimitive` and `Fin 17`. -/
@[instance_reducible]
def equivFin17 : ShephardToddMaximalPrimitive ≃ Fin 17 where
  toFun := toFin17
  invFun := ofFin17
  left_inv M := by cases M <;> rfl
  right_inv := by decide

@[simp, grind =]
lemma equivFin17_apply (M : ShephardToddMaximalPrimitive) : equivFin17 M = M.toFin17 := rfl

@[simp, grind =]
lemma equivFin17_symm_apply (i : Fin 17) : equivFin17.symm i = ofFin17 i := rfl

@[simp, grind =]
theorem ofFin17_toFin17 (M : ShephardToddMaximalPrimitive) : ofFin17 M.toFin17 = M :=
  equivFin17.left_inv M

@[simp, grind =]
theorem toFin17_ofFin17 (i : Fin 17) : (ofFin17 i).toFin17 = i :=
  equivFin17.right_inv i

/-- Explicit `Fintype` instance on `ShephardToddMaximalPrimitive` induced by `equivFin17`. -/
@[instance_reducible]
instance instFintype : Fintype ShephardToddMaximalPrimitive :=
  Fintype.ofEquiv (Fin 17) equivFin17.symm

/-- Default witness `G7` inhabiting `ShephardToddMaximalPrimitive`. -/
instance instInhabited : Inhabited ShephardToddMaximalPrimitive := ⟨.G7⟩

/-- Nontriviality of `ShephardToddMaximalPrimitive`, witnessed by `G7 ≠ G11`. -/
instance instNontrivial : Nontrivial ShephardToddMaximalPrimitive := ⟨⟨.G7, .G11, by decide⟩⟩

/-- There are $17$ maximal primitive complex reflection group labels. -/
@[simp]
theorem card : Fintype.card ShephardToddMaximalPrimitive = 17 := rfl

/-- Canonical inclusion of the $17$ maximal primitive group labels into all $34$ primitive group
labels `ShephardToddPrimitive`. -/
def toPrimitive : ShephardToddMaximalPrimitive → ShephardToddPrimitive
  | .G7 => .G7 | .G11 => .G11 | .G19 => .G19 | .G23 => .G23 | .G24 => .G24 | .G26 => .G26
  | .G27 => .G27 | .G28 => .G28 | .G29 => .G29 | .G30 => .G30 | .G31 => .G31 | .G32 => .G32
  | .G33 => .G33 | .G34 => .G34 | .G35 => .G35 | .G36 => .G36 | .G37 => .G37

/-- Inclusion `ShephardToddMaximalPrimitive.toPrimitive` is injective. -/
theorem toPrimitive_injective : Function.Injective toPrimitive := by
  intro M₁ M₂ h; cases M₁ <;> cases M₂ <;> cases h <;> rfl

/-- Tabulated rank $r$ of a maximal primitive group label $M$. -/
def rank (M : ShephardToddMaximalPrimitive) : ℕ := M.toPrimitive.rank

lemma rank_def (M : ShephardToddMaximalPrimitive) : M.rank = M.toPrimitive.rank := rfl

/-- Tabulated group order $|M|$ of a maximal primitive group label $M$. -/
def groupOrder (M : ShephardToddMaximalPrimitive) : ℕ := M.toPrimitive.groupOrder

lemma groupOrder_def (M : ShephardToddMaximalPrimitive) :
    M.groupOrder = M.toPrimitive.groupOrder := rfl

/-- List of reflection-orbit orders $[k_1, \ldots, k_m]$ of a maximal primitive group label $M$.
-/
def orbitOrders (M : ShephardToddMaximalPrimitive) : List ℕ := M.toPrimitive.orbitOrders

lemma orbitOrders_def (M : ShephardToddMaximalPrimitive) :
    M.orbitOrders = M.toPrimitive.orbitOrders := rfl

/-- Full notation triple $(r, |M|, [k_1, \ldots, k_m])$ indexing $M_{r, |M|}^{(k_1, \ldots, k_m)}$
for a maximal primitive complex reflection group label $M$. -/
def notationIndex (M : ShephardToddMaximalPrimitive) : ℕ × ℕ × List ℕ :=
  (M.toPrimitive.rank, M.toPrimitive.groupOrder, M.toPrimitive.orbitOrders)

lemma notationIndex_def (M : ShephardToddMaximalPrimitive) :
    M.notationIndex =
      (M.toPrimitive.rank, M.toPrimitive.groupOrder, M.toPrimitive.orbitOrders) := rfl

/-- The notation index $(r, |M|, [k_1, \ldots, k_m])$ of $G_7$ is $(2, 144, [2, 3, 3])$. -/
@[simp]
theorem notationIndex_G7 : G7.notationIndex = (2, 144, [2, 3, 3]) := rfl

/-- The notation index $(r, |M|, [k_1, \ldots, k_m])$ of $G_{11}$ is $(2, 576, [2, 4, 3])$. -/
@[simp]
theorem notationIndex_G11 : G11.notationIndex = (2, 576, [2, 4, 3]) := rfl

/-- The notation index $(r, |M|, [k_1, \ldots, k_m])$ of $G_{19}$ is $(2, 3600, [2, 3, 5])$. -/
@[simp]
theorem notationIndex_G19 : G19.notationIndex = (2, 3600, [2, 3, 5]) := rfl

/-- The notation index $(r, |M|, [k_1, \ldots, k_m])$ of $G_{37}$ is $(8, 696729600, [2])$. -/
@[simp]
theorem notationIndex_G37 : G37.notationIndex = (8, 696729600, [2]) := rfl

/-- The pair `(M.toPrimitive.rank, M.toPrimitive.groupOrder)` uniquely determines a maximal
primitive complex reflection group label $M$ (separating in particular $G_{33}$ and $G_{35}$ of
shared order $51840$ by ranks $5$ and $6$). -/
theorem rank_and_groupOrder_toPrimitive_injective :
    Function.Injective fun M : ShephardToddMaximalPrimitive ↦
      (M.toPrimitive.rank, M.toPrimitive.groupOrder) := by
  intro M₁ M₂ h; cases M₁ <;> cases M₂ <;> cases h <;> rfl

/-- The pair `(M.rank, M.groupOrder)` uniquely determines a maximal primitive group label $M$. -/
theorem rank_and_groupOrder_injective :
    Function.Injective fun M : ShephardToddMaximalPrimitive ↦ (M.rank, M.groupOrder) :=
  rank_and_groupOrder_toPrimitive_injective

/-- The notation triple `M.notationIndex` uniquely determines $M$. -/
theorem notationIndex_injective : Function.Injective notationIndex := by
  intro M₁ M₂ h; cases M₁ <;> cases M₂ <;> cases h <;> rfl

end ShephardToddMaximalPrimitive

namespace ShephardToddPrimitive

/-- Maps each of the $34$ primitive group labels $G_4, \ldots, G_{37}$ to the unique maximal
primitive group label sharing its projective collineation class. -/
def maximalRepresentative : ShephardToddPrimitive → ShephardToddMaximalPrimitive
  | .G4 | .G5 | .G6 | .G7 => .G7 | .G8 | .G9 | .G10 | .G11 | .G12 | .G13 | .G14 | .G15 => .G11
  | .G16 | .G17 | .G18 | .G19 | .G20 | .G21 | .G22 => .G19
  | .G23 => .G23 | .G24 => .G24 | .G25 | .G26 => .G26 | .G27 => .G27
  | .G28 => .G28 | .G29 => .G29 | .G30 => .G30 | .G31 => .G31 | .G32 => .G32
  | .G33 => .G33 | .G34 => .G34 | .G35 => .G35 | .G36 => .G36 | .G37 => .G37

/-- Every maximal primitive group label is fixed by `maximalRepresentative` after inclusion via
`ShephardToddMaximalPrimitive.toPrimitive`. -/
@[simp, grind =]
theorem maximalRepresentative_toPrimitive (M : ShephardToddMaximalPrimitive) :
    M.toPrimitive.maximalRepresentative = M := by cases M <;> rfl

/-- The collineation-class projection `maximalRepresentative` is surjective. -/
theorem maximalRepresentative_surjective : Function.Surjective maximalRepresentative :=
  fun M ↦ ⟨M.toPrimitive, maximalRepresentative_toPrimitive M⟩

/-- Every primitive group label has the same rank as its maximal collineation representative. -/
@[simp, grind =]
theorem rank_toPrimitive_maximalRepresentative (G : ShephardToddPrimitive) :
    G.maximalRepresentative.toPrimitive.rank = G.rank := by cases G <;> rfl

/-- Every primitive group label has the same collineation order as its maximal collineation
representative. -/
@[simp, grind =]
theorem collineationOrder_toPrimitive_maximalRepresentative (G : ShephardToddPrimitive) :
    G.maximalRepresentative.toPrimitive.collineationOrder = G.collineationOrder := by
  cases G <;> rfl

/-- The center order of every primitive group label divides the center order of its maximal
collineation representative. -/
theorem centerOrder_dvd_centerOrder_maximalRepresentative (G : ShephardToddPrimitive) :
    G.centerOrder ∣ G.maximalRepresentative.toPrimitive.centerOrder := by cases G <;> decide

/-- The group order of every primitive group label divides the group order of its maximal
collineation representative. -/
theorem groupOrder_dvd_groupOrder_maximalRepresentative (G : ShephardToddPrimitive) :
    G.groupOrder ∣ G.maximalRepresentative.toPrimitive.groupOrder := by cases G <;> decide

end ShephardToddPrimitive

/-- Enumeration of the $3$ full-rank imprimitive complex reflection group labels $G(4, 2, 2)$,
$G(3, 3, 3)$, and $G(2, 2, 4)$ occurring as normal reflection subgroups of primitive complex
reflection groups. -/
inductive ImprimitiveNormalInPrimitive : Type
  | G422 | G333 | G224
  deriving DecidableEq, Repr

namespace ImprimitiveNormalInPrimitive

/-- Zero-based position in `Fin 3` of each imprimitive normal reflection subgroup label. -/
def toFin3 : ImprimitiveNormalInPrimitive → Fin 3
  | .G422 => 0 | .G333 => 1 | .G224 => 2

/-- Inverse map from `Fin 3` to `ImprimitiveNormalInPrimitive` sending $0, 1, 2$ to
$G(4, 2, 2), G(3, 3, 3), G(2, 2, 4)$. -/
def ofFin3 (i : Fin 3) : ImprimitiveNormalInPrimitive :=
  match i.val with
  | 0 => .G422 | 1 => .G333 | _ => .G224

/-- Explicit bijection between `ImprimitiveNormalInPrimitive` and `Fin 3`. -/
@[instance_reducible]
def equivFin3 : ImprimitiveNormalInPrimitive ≃ Fin 3 where
  toFun := toFin3
  invFun := ofFin3
  left_inv H := by cases H <;> rfl
  right_inv := by decide

@[simp, grind =]
lemma equivFin3_apply (H : ImprimitiveNormalInPrimitive) : equivFin3 H = H.toFin3 := rfl

@[simp, grind =]
lemma equivFin3_symm_apply (i : Fin 3) : equivFin3.symm i = ofFin3 i := rfl

@[simp, grind =]
theorem ofFin3_toFin3 (H : ImprimitiveNormalInPrimitive) : ofFin3 H.toFin3 = H :=
  equivFin3.left_inv H

@[simp, grind =]
theorem toFin3_ofFin3 (i : Fin 3) : (ofFin3 i).toFin3 = i :=
  equivFin3.right_inv i

/-- Explicit `Fintype` instance on `ImprimitiveNormalInPrimitive` induced by `equivFin3`. -/
@[instance_reducible]
instance instFintype : Fintype ImprimitiveNormalInPrimitive :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Default witness `G422` inhabiting `ImprimitiveNormalInPrimitive`. -/
instance instInhabited : Inhabited ImprimitiveNormalInPrimitive := ⟨.G422⟩

/-- Nontriviality of `ImprimitiveNormalInPrimitive`, witnessed by `G422 ≠ G333`. -/
instance instNontrivial : Nontrivial ImprimitiveNormalInPrimitive :=
  ⟨⟨.G422, .G333, by decide⟩⟩

/-- There are $3$ full-rank imprimitive normal reflection subgroup labels. -/
@[simp]
theorem card : Fintype.card ImprimitiveNormalInPrimitive = 3 := rfl

/-- Shephard–Todd parameter triple $(m, p, r)$ for each of the $3$ labels $G(4, 2, 2)$,
$G(3, 3, 3)$, and $G(2, 2, 4)$. -/
def params : ImprimitiveNormalInPrimitive → ℕ × ℕ × ℕ
  | .G422 => (4, 2, 2) | .G333 => (3, 3, 3) | .G224 => (2, 2, 4)

lemma params_def (H : ImprimitiveNormalInPrimitive) :
    H.params =
      match H with
      | .G422 => (4, 2, 2) | .G333 => (3, 3, 3) | .G224 => (2, 2, 4) := rfl

@[simp]
theorem params_G422 : G422.params = (4, 2, 2) := rfl

@[simp]
theorem params_G333 : G333.params = (3, 3, 3) := rfl

@[simp]
theorem params_G224 : G224.params = (2, 2, 4) := rfl

/-- The parameter triple $(m, p, r)$ uniquely determines each of the $3$ imprimitive normal
reflection subgroup labels. -/
theorem params_injective : Function.Injective params := by
  intro H₁ H₂ h; cases H₁ <;> cases H₂ <;> cases h <;> rfl

/-- Ambient rank $r = \mathrm{params}(H).2.2 \in \{2, 3, 4\}$ of an imprimitive normal reflection
subgroup label $H$. -/
def rank (H : ImprimitiveNormalInPrimitive) : ℕ := H.params.2.2

lemma rank_def (H : ImprimitiveNormalInPrimitive) : H.rank = H.params.2.2 := rfl

@[simp]
theorem rank_G422 : G422.rank = 2 := rfl

@[simp]
theorem rank_G333 : G333.rank = 3 := rfl

@[simp]
theorem rank_G224 : G224.rank = 4 := rfl

/-- Every full-rank imprimitive normal reflection subgroup label has rank at least $2$. -/
theorem two_le_rank (H : ImprimitiveNormalInPrimitive) : 2 ≤ H.rank := by cases H <;> decide

/-- Every full-rank imprimitive normal reflection subgroup label has rank at most $4$. -/
theorem rank_le_four (H : ImprimitiveNormalInPrimitive) : H.rank ≤ 4 := by cases H <;> decide

end ImprimitiveNormalInPrimitive

end MaximalAndImprimitiveLabels

end ComplexReflectionGroup
