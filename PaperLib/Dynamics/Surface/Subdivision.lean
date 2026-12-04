module

public import PaperLib.Dynamics.Surface.Origami

import Mathlib.Data.ZMod.Basic

/-!
# Torus Origamis and Square Subdivisions of Combinatorial Origamis

This module develops the $m \times m$ torus origami `Dynamics.Origami.torus` on
`ZMod m × ZMod m` (with vertical row `i` and horizontal column `j`), the $m \times m$ square
subdivision `Dynamics.Origami.subdivide` of a combinatorial origami $O$ on
`Sq × ZMod m × ZMod m`, the canonical grid-position covering `Dynamics.Origami.subdivideProj` onto
`Dynamics.Origami.torus m`, the corner commutator and vertex decomposition of $O^{(m)}$ into
`O.Vertices` plus regular interior subsquare vertices, and invariance of connectedness and
topological genus under positive square subdivision.

## Main declarations

- `Dynamics.Origami.torus`, `Dynamics.Origami.cornerPerm_torus`,
  `Dynamics.Origami.torusVerticesEquivProd`, `Dynamics.Origami.vertexRamification_torus`,
  `Dynamics.Origami.isConnected_torus`, `Dynamics.Origami.card_vertices_torus`,
  `Dynamics.Origami.genus_torus`: the $m \times m$ torus origami $T_m$, its trivial corner
  commutator, vertex equivalence `(Origami.torus m).Vertices ≃ ZMod m × ZMod m`, connectedness,
  vertex cardinality $m^2$, and genus $1$ for $m > 0$.
- `Dynamics.Origami.subdivide`, `Dynamics.Origami.subdivideProj`,
  `Dynamics.Origami.isCovering_subdivideProj`: the $m \times m$ square subdivision $O^{(m)}$ of an
  origami $O$ and its canonical origami covering onto $T_m$.
- `Dynamics.Origami.cornerPerm_subdivide_apply`, `Dynamics.Origami.cornerPerm_subdivide_zpow_apply`,
  `Dynamics.Origami.subdivideVertexEmbed`, `Dynamics.Origami.subdivideVerticesEquiv`: explicit
  corner commutator formula on $O^{(m)}$, corner vertex embedding preserving ramification indices
  and zero orders, and disjoint-union equivalence
  `O.Vertices ⊕ {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)} ≃ (O.subdivide m).Vertices`.
- `Dynamics.Origami.isConnected_subdivide_iff`, `Dynamics.Origami.card_vertices_subdivide`,
  `Dynamics.Origami.genus_subdivide`: connectedness equivalence, vertex count formula
  $|V(O^{(m)})| = |V(O)| + |\mathrm{Sq}|(m^2 - 1)$, and genus invariance $g(O^{(m)}) = g(O)$.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section Torus

/-- Horizontal right-neighbor permutation on `ZMod m × ZMod m`, incrementing the column `j` in
`(i, j)` by $1$. -/
def torusσa (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 1)
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 1)

/-- Definitional formula for `Origami.torusσa m`. -/
lemma torusσa_def (m : ℕ) :
    torusσa m =
      { toFun := fun p ↦ (p.1, p.2 + 1)
        invFun := fun p ↦ (p.1, p.2 - 1)
        left_inv := fun p ↦ Prod.ext rfl (add_sub_cancel_right p.2 1)
        right_inv := fun p ↦ Prod.ext rfl (sub_add_cancel p.2 1) } := rfl

/-- Vertical top-neighbor permutation on `ZMod m × ZMod m`, incrementing the row `i` in `(i, j)`
by $1$. -/
def torusσb (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 1) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 1) rfl

/-- Definitional formula for `Origami.torusσb m`. -/
lemma torusσb_def (m : ℕ) :
    torusσb m =
      { toFun := fun p ↦ (p.1 + 1, p.2)
        invFun := fun p ↦ (p.1 - 1, p.2)
        left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 1) rfl
        right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 1) rfl } := rfl

/-- The $m \times m$ square-tiled torus origami $T_m$ on `ZMod m × ZMod m`, where `(i, j)` has
vertical row `i` and horizontal column `j`. -/
def torus (m : ℕ) : Origami (ZMod m × ZMod m) :=
  ⟨torusσa m, torusσb m⟩

/-- Definitional formula for `Origami.torus m`. -/
lemma torus_def (m : ℕ) : torus m = ⟨torusσa m, torusσb m⟩ := rfl

/-- Evaluation of `(Origami.torus m).σa` on `(i, j)`. -/
@[simp, grind =]
lemma torus_σa_apply (m : ℕ) (i j : ZMod m) : (torus m).σa (i, j) = (i, j + 1) := rfl

/-- Evaluation of `(Origami.torus m).σb` on `(i, j)`. -/
@[simp, grind =]
lemma torus_σb_apply (m : ℕ) (i j : ZMod m) : (torus m).σb (i, j) = (i + 1, j) := rfl

/-- Evaluation of `(Origami.torus m).σa⁻¹` on `(i, j)`. -/
@[simp, grind =]
lemma torus_σa_inv_apply (m : ℕ) (i j : ZMod m) : (torus m).σa⁻¹ (i, j) = (i, j - 1) := rfl

/-- Evaluation of `(Origami.torus m).σb⁻¹` on `(i, j)`. -/
@[simp, grind =]
lemma torus_σb_inv_apply (m : ℕ) (i j : ZMod m) : (torus m).σb⁻¹ (i, j) = (i - 1, j) := rfl

private lemma torus_σa_pow_apply (m n : ℕ) (i j : ZMod m) :
    ((torus m).σa ^ n) (i, j) = (i, j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, torus_σa_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma torus_σb_pow_apply (m n : ℕ) (i j : ZMod m) :
    ((torus m).σb ^ n) (i, j) = (i + n, j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, torus_σb_apply, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Integer iterates of `(Origami.torus m).σa` shift the column coordinate by `k`. -/
@[simp, grind =]
lemma torus_σa_zpow_apply (m : ℕ) (k : ℤ) (i j : ZMod m) :
    ((torus m).σa ^ k) (i, j) = (i, j + k) := by
  cases k with
  | ofNat n => simpa using torus_σa_pow_apply m n i j
  | negSucc n =>
    apply ((torus m).σa ^ (n + 1)).injective
    have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    have h1 : ((torus m).σa ^ (n + 1 : ℕ)) * ((torus m).σa ^ Int.negSucc n) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have lhs : ((torus m).σa ^ (n + 1)) (((torus m).σa ^ Int.negSucc n) (i, j)) = (i, j) := by
      change (((torus m).σa ^ (n + 1)) * ((torus m).σa ^ Int.negSucc n)) (i, j) = (i, j)
      rw [h1]; rfl
    rw [lhs, torus_σa_pow_apply]
    ext
    · rfl
    · simp [Int.negSucc_eq, add_assoc]

/-- Integer iterates of `(Origami.torus m).σb` shift the row coordinate by `k`. -/
@[simp, grind =]
lemma torus_σb_zpow_apply (m : ℕ) (k : ℤ) (i j : ZMod m) :
    ((torus m).σb ^ k) (i, j) = (i + k, j) := by
  cases k with
  | ofNat n => simpa using torus_σb_pow_apply m n i j
  | negSucc n =>
    apply ((torus m).σb ^ (n + 1)).injective
    have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    have h1 : ((torus m).σb ^ (n + 1 : ℕ)) * ((torus m).σb ^ Int.negSucc n) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have lhs : ((torus m).σb ^ (n + 1)) (((torus m).σb ^ Int.negSucc n) (i, j)) = (i, j) := by
      change (((torus m).σb ^ (n + 1)) * ((torus m).σb ^ Int.negSucc n)) (i, j) = (i, j)
      rw [h1]; rfl
    rw [lhs, torus_σb_pow_apply]
    ext
    · simp [Int.negSucc_eq, add_assoc]
    · rfl

/-- For every $m \in \mathbb{N}$, the $m \times m$ torus origami `Origami.torus m` has trivial
corner commutator $\sigma_c = 1$. -/
@[simp, grind =]
theorem cornerPerm_torus (m : ℕ) : (torus m).cornerPerm = 1 := by
  ext ⟨i, j⟩ <;> simp [cornerPerm_apply]

/-- Because `(Origami.torus m).cornerPerm = 1`, the canonical vertex projection `vertexMk` on
`Origami.torus m` is injective. -/
theorem vertexMk_torus_injective (m : ℕ) : Function.Injective (torus m).vertexMk := by
  intro p₁ p₂ h
  rcases ((torus m).vertexMk_eq_iff p₁ p₂).mp h with ⟨k, rfl⟩
  simp [cornerPerm_torus]

/-- Equivalence `(Origami.torus m).Vertices ≃ ZMod m × ZMod m` inverse to
`(Origami.torus m).vertexMk`, sending `[p]` to `p`. -/
def torusVerticesEquivProd (m : ℕ) : (torus m).Vertices ≃ ZMod m × ZMod m where
  toFun v := Quotient.liftOn v _root_.id fun p₁ p₂ h ↦ by
    rcases ((torus m).vertexMk_eq_iff p₁ p₂).mp (Quotient.sound h) with ⟨k, rfl⟩
    simp [cornerPerm_torus]
  invFun := (torus m).vertexMk
  left_inv v := by
    obtain ⟨p, rfl⟩ := (torus m).vertexMk_surjective v
    rfl
  right_inv p := rfl

/-- Inverse of `Origami.torusVerticesEquivProd m` is `(Origami.torus m).vertexMk`. -/
lemma torusVerticesEquivProd_def (m : ℕ) :
    (torusVerticesEquivProd m).symm = (torus m).vertexMk := rfl

/-- Evaluation of `Origami.torusVerticesEquivProd m` on a vertex class
`(Origami.torus m).vertexMk p`. -/
@[simp, grind =]
lemma torusVerticesEquivProd_vertexMk (m : ℕ) (p : ZMod m × ZMod m) :
    torusVerticesEquivProd m ((torus m).vertexMk p) = p := rfl

/-- Evaluation of `(Origami.torusVerticesEquivProd m).symm` on a grid square `p`. -/
@[simp, grind =]
lemma torusVerticesEquivProd_symm_apply (m : ℕ) (p : ZMod m × ZMod m) :
    (torusVerticesEquivProd m).symm p = (torus m).vertexMk p := rfl

/-- Every vertex of `Origami.torus m` has ramification index $1$. -/
@[simp, grind =]
theorem vertexRamification_torus (m : ℕ) (v : (torus m).Vertices) :
    (torus m).vertexRamification v = 1 := by
  obtain ⟨p, rfl⟩ := (torus m).vertexMk_surjective v
  simp [vertexRamification_vertexMk, cornerPerm_torus]

/-- Every vertex of `Origami.torus m` has Abelian differential zero order $0$. -/
@[simp, grind =]
theorem vertexZeroOrder_torus (m : ℕ) (v : (torus m).Vertices) :
    (torus m).vertexZeroOrder v = 0 := by
  rw [vertexZeroOrder_def, vertexRamification_torus]

/-- For positive $m$ (`[NeZero m]`), the $m \times m$ torus origami `Origami.torus m` is
connected. -/
theorem isConnected_torus (m : ℕ) [NeZero m] : (torus m).IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨(0, 0)⟩, ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩⟩
  let di : ℕ := (i₂ - i₁).val
  let dj : ℕ := (j₂ - j₁).val
  have hmem : (torus m).σb ^ di * (torus m).σa ^ dj ∈ (torus m).monodromySubgroup :=
    Subgroup.mul_mem (torus m).monodromySubgroup
      (Subgroup.pow_mem (torus m).monodromySubgroup (torus m).σb_mem_monodromySubgroup di)
      (Subgroup.pow_mem (torus m).monodromySubgroup (torus m).σa_mem_monodromySubgroup dj)
  refine ⟨⟨(torus m).σb ^ di * (torus m).σa ^ dj, hmem⟩, ?_⟩
  change ((torus m).σb ^ di) (((torus m).σa ^ dj) (i₁, j₁)) = (i₂, j₂)
  rw [torus_σa_pow_apply, torus_σb_pow_apply]
  ext <;> simp [di, dj]

/-- Convenience form of `isConnected_torus` under an explicit positivity hypothesis `0 < m`. -/
theorem isConnected_torus_of_pos {m : ℕ} (hm : 0 < m) : (torus m).IsConnected := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact isConnected_torus m

/-- For positive $m$ (`[NeZero m]`), `(Origami.torus m).Vertices` has cardinality $m^2$. -/
@[simp]
theorem card_vertices_torus (m : ℕ) [NeZero m] :
    Fintype.card (torus m).Vertices = m ^ 2 := by
  rw [Fintype.card_congr (torusVerticesEquivProd m), Fintype.card_prod, ZMod.card, sq]

/-- Convenience form of `card_vertices_torus` under `0 < m` (with `[Finite (ZMod m)]`). -/
theorem card_vertices_torus_of_pos {m : ℕ} [Finite (ZMod m)] (hm : 0 < m) :
    Fintype.card (torus m).Vertices = m ^ 2 := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  convert card_vertices_torus m

/-- For positive $m$ (`[NeZero m]`), `Origami.torus m` has topological genus $1$. -/
@[simp, grind =]
theorem genus_torus (m : ℕ) [NeZero m] : (torus m).genus = 1 := by
  rw [genus_of_nonempty, card_vertices_torus, Fintype.card_prod, ZMod.card, ← sq, Nat.sub_self]

/-- Convenience form of `genus_torus` under `0 < m` (with `[Fintype (ZMod m)]`). -/
theorem genus_torus_of_pos {m : ℕ} [Fintype (ZMod m)] (hm : 0 < m) :
    (torus m).genus = 1 := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  convert genus_torus m

end Torus

section Subdivision

variable {Sq : Type*}

/-- Horizontal right-neighbor permutation of the $m \times m$ square subdivision of $O$: increments
the column `j` by $1$, applying `O.σa` when wrapping across `j + 1 = 0`. -/
def subdivideσa (O : Origami Sq) (m : ℕ) : Equiv.Perm (Sq × ZMod m × ZMod m) where
  toFun p := (if p.2.2 + 1 = 0 then O.σa p.1 else p.1, p.2.1, p.2.2 + 1)
  invFun p := (if p.2.2 = 0 then O.σa⁻¹ p.1 else p.1, p.2.1, p.2.2 - 1)
  left_inv := fun ⟨a, i, j⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext rfl (add_sub_cancel_right j 1))
    dsimp; split_ifs <;> simp
  right_inv := fun ⟨a, i, j⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext rfl (sub_add_cancel j 1))
    dsimp; by_cases h : j = 0 <;> simp [h]

/-- Pointwise evaluation of `O.subdivideσa m` on `(a, i, j)`. -/
lemma subdivideσa_def (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    O.subdivideσa m (a, i, j) = (if j + 1 = 0 then O.σa a else a, i, j + 1) := rfl

/-- Vertical top-neighbor permutation of the $m \times m$ square subdivision of $O$: increments
the row `i` by $1$, applying `O.σb` when wrapping across `i + 1 = 0`. -/
def subdivideσb (O : Origami Sq) (m : ℕ) : Equiv.Perm (Sq × ZMod m × ZMod m) where
  toFun p := (if p.2.1 + 1 = 0 then O.σb p.1 else p.1, p.2.1 + 1, p.2.2)
  invFun p := (if p.2.1 = 0 then O.σb⁻¹ p.1 else p.1, p.2.1 - 1, p.2.2)
  left_inv := fun ⟨a, i, j⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext (add_sub_cancel_right i 1) rfl)
    dsimp; split_ifs <;> simp
  right_inv := fun ⟨a, i, j⟩ ↦ by
    refine Prod.ext ?_ (Prod.ext (sub_add_cancel i 1) rfl)
    dsimp; by_cases h : i = 0 <;> simp [h]

/-- Pointwise evaluation of `O.subdivideσb m` on `(a, i, j)`. -/
lemma subdivideσb_def (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    O.subdivideσb m (a, i, j) = (if i + 1 = 0 then O.σb a else a, i + 1, j) := rfl

/-- The $m \times m$ square subdivision $O^{(m)}$ of an origami $O$ on `Sq × ZMod m × ZMod m`. -/
def subdivide (O : Origami Sq) (m : ℕ) : Origami (Sq × ZMod m × ZMod m) :=
  ⟨O.subdivideσa m, O.subdivideσb m⟩

/-- Definitional formula for `O.subdivide m`. -/
lemma subdivide_def (O : Origami Sq) (m : ℕ) :
    O.subdivide m = ⟨O.subdivideσa m, O.subdivideσb m⟩ := rfl

/-- Evaluation of `(O.subdivide m).σa` on `(a, i, j)`. -/
@[simp, grind =]
lemma subdivide_σa_apply (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    (O.subdivide m).σa (a, i, j) = (if j + 1 = 0 then O.σa a else a, i, j + 1) := rfl

/-- Evaluation of `(O.subdivide m).σb` on `(a, i, j)`. -/
@[simp, grind =]
lemma subdivide_σb_apply (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    (O.subdivide m).σb (a, i, j) = (if i + 1 = 0 then O.σb a else a, i + 1, j) := rfl

/-- Evaluation of `(O.subdivide m).σa⁻¹` on `(a, i, j)`. -/
@[simp, grind =]
lemma subdivide_σa_inv_apply (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    (O.subdivide m).σa⁻¹ (a, i, j) = (if j = 0 then O.σa⁻¹ a else a, i, j - 1) := rfl

/-- Evaluation of `(O.subdivide m).σb⁻¹` on `(a, i, j)`. -/
@[simp, grind =]
lemma subdivide_σb_inv_apply (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    (O.subdivide m).σb⁻¹ (a, i, j) = (if i = 0 then O.σb⁻¹ a else a, i - 1, j) := rfl

/-- Canonical grid-position projection $\pi_m : \mathrm{Sq} \times \mathbb{Z}/m\mathbb{Z} \times
\mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ sending
`(a, i, j)` to `(i, j)`. -/
def subdivideProj (Sq : Type*) (m : ℕ) : Sq × ZMod m × ZMod m → ZMod m × ZMod m :=
  Prod.snd

/-- Definitional equality `subdivideProj Sq m = Prod.snd`. -/
lemma subdivideProj_def (Sq : Type*) (m : ℕ) : subdivideProj Sq m = Prod.snd := rfl

/-- Evaluation of `Origami.subdivideProj Sq m` on `(a, i, j)`. -/
@[simp, grind =]
lemma subdivideProj_apply (m : ℕ) (a : Sq) (i j : ZMod m) :
    subdivideProj Sq m (a, i, j) = (i, j) := rfl

/-- For every origami $O$ and $m \in \mathbb{N}$, `Origami.subdivideProj Sq m` is an origami
covering from `O.subdivide m` onto `Origami.torus m`. -/
theorem isCovering_subdivideProj (O : Origami Sq) (m : ℕ) :
    IsCovering (O.subdivide m) (torus m) (subdivideProj Sq m) := by
  rw [isCovering_iff]
  exact ⟨fun ⟨a, i, j⟩ ↦ rfl, fun ⟨a, i, j⟩ ↦ rfl⟩

/-- Explicit evaluation of `(O.subdivide m).cornerPerm` on `(a, i, j)`: at `(i, j) = (-1, -1)` it
acts on `a` by `O.cornerPerm`, and at all other subsquares it acts as the identity. -/
theorem cornerPerm_subdivide_apply (O : Origami Sq) (m : ℕ) (a : Sq) (i j : ZMod m) :
    (O.subdivide m).cornerPerm (a, i, j) =
      (if i = -1 ∧ j = -1 then O.cornerPerm a else a, i, j) := by
  have hi : i + 1 = 0 ↔ i = -1 := add_eq_zero_iff_eq_neg
  have hj : j + 1 = 0 ↔ j = -1 := add_eq_zero_iff_eq_neg
  rw [cornerPerm_apply, subdivide_σb_apply, subdivide_σa_apply, subdivide_σb_inv_apply,
    subdivide_σa_inv_apply]
  refine Prod.ext ?_ (Prod.ext (add_sub_cancel_right i 1) (add_sub_cancel_right j 1))
  by_cases hi0 : i = -1 <;> by_cases hj0 : j = -1 <;>
    simp [hi, hj, hi0, hj0, cornerPerm_apply]

/-- At the upper-right subsquare corner `(-1, -1)`, `(O.subdivide m).cornerPerm` applies
`O.cornerPerm` to the first coordinate. -/
@[simp, grind =]
lemma cornerPerm_subdivide_corner (O : Origami Sq) (m : ℕ) (a : Sq) :
    (O.subdivide m).cornerPerm (a, -1, -1) = (O.cornerPerm a, -1, -1) := by
  rw [cornerPerm_subdivide_apply]; simp

/-- Away from the upper-right subsquare corner `(-1, -1)`, `(O.subdivide m).cornerPerm` fixes
`(a, i, j)`. -/
lemma cornerPerm_subdivide_of_ne (O : Origami Sq) (m : ℕ) (a : Sq) {i j : ZMod m}
    (h : (i, j) ≠ (-1, -1)) :
    (O.subdivide m).cornerPerm (a, i, j) = (a, i, j) := by
  have h' : ¬ (i = -1 ∧ j = -1) := fun hc ↦ h (Prod.ext hc.1 hc.2)
  rw [cornerPerm_subdivide_apply]; simp [h']

/-- Integer powers of `(O.subdivide m).cornerPerm` act as `O.cornerPerm ^ k` on `(a, -1, -1)` and as
the identity on all other subsquares. -/
theorem cornerPerm_subdivide_zpow_apply (O : Origami Sq) (m : ℕ) (k : ℤ) (a : Sq)
    (i j : ZMod m) :
    ((O.subdivide m).cornerPerm ^ k) (a, i, j) =
      (if i = -1 ∧ j = -1 then (O.cornerPerm ^ k) a else a, i, j) := by
  have hpow : ∀ (n : ℕ) (b : Sq),
      ((O.subdivide m).cornerPerm ^ n) (b, i, j) =
        (if i = -1 ∧ j = -1 then (O.cornerPerm ^ n) b else b, i, j) := fun n ↦ by
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      rw [pow_succ', Equiv.Perm.mul_apply, ih, cornerPerm_subdivide_apply]
      by_cases h : i = -1 ∧ j = -1 <;> simp [h, pow_succ', Equiv.Perm.mul_apply]
  cases k with
  | ofNat n => exact hpow n a
  | negSucc n =>
    apply ((O.subdivide m).cornerPerm ^ (n + 1)).injective
    have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    have h1 : ((O.subdivide m).cornerPerm ^ (n + 1 : ℕ)) *
        ((O.subdivide m).cornerPerm ^ Int.negSucc n) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have h2 : (O.cornerPerm ^ (n + 1 : ℕ)) * (O.cornerPerm ^ Int.negSucc n) = 1 := by
      rw [← zpow_natCast, ← zpow_add, hz, zpow_zero]
    have lhs : ((O.subdivide m).cornerPerm ^ (n + 1))
        (((O.subdivide m).cornerPerm ^ Int.negSucc n) (a, i, j)) = (a, i, j) := by
      change (((O.subdivide m).cornerPerm ^ (n + 1)) *
        ((O.subdivide m).cornerPerm ^ Int.negSucc n)) (a, i, j) = (a, i, j)
      rw [h1]; rfl
    rw [lhs, hpow]
    by_cases h : i = -1 ∧ j = -1
    · simp only [h, and_self, ↓reduceIte]
      have ha : (O.cornerPerm ^ (n + 1)) ((O.cornerPerm ^ Int.negSucc n) a) = a := by
        change ((O.cornerPerm ^ (n + 1)) * (O.cornerPerm ^ Int.negSucc n)) a = a
        rw [h2]; rfl
      rw [ha]
    · simp [h]

/-- Embedding `O.Vertices → (O.subdivide m).Vertices` sending `[a]_O` to `[(a, -1, -1)]_{O^{(m)}}`
at the upper-right subsquare corner. -/
def subdivideVertexEmbed (O : Origami Sq) (m : ℕ) (v : O.Vertices) : (O.subdivide m).Vertices :=
  Quotient.liftOn v (fun a ↦ (O.subdivide m).vertexMk (a, -1, -1)) fun a₁ a₂ h ↦ by
    rcases (O.vertexMk_eq_iff a₁ a₂).mp (Quotient.sound h) with ⟨k, rfl⟩
    exact ((O.subdivide m).vertexMk_eq_iff (a₁, -1, -1) ((O.cornerPerm ^ k) a₁, -1, -1)).mpr
      ⟨k, by rw [cornerPerm_subdivide_zpow_apply]; simp⟩

/-- Definitional formula for `O.subdivideVertexEmbed m`. -/
lemma subdivideVertexEmbed_def (O : Origami Sq) (m : ℕ) (v : O.Vertices) :
    O.subdivideVertexEmbed m v =
      Quotient.liftOn v (fun a ↦ (O.subdivide m).vertexMk (a, -1, -1)) (fun a₁ a₂ h ↦ by
        rcases (O.vertexMk_eq_iff a₁ a₂).mp (Quotient.sound h) with ⟨k, rfl⟩
        exact ((O.subdivide m).vertexMk_eq_iff (a₁, -1, -1) ((O.cornerPerm ^ k) a₁, -1, -1)).mpr
          ⟨k, by rw [cornerPerm_subdivide_zpow_apply]; simp⟩) := rfl

/-- Evaluation of `O.subdivideVertexEmbed m` on a vertex class `O.vertexMk a`. -/
@[simp, grind =]
lemma subdivideVertexEmbed_vertexMk (O : Origami Sq) (m : ℕ) (a : Sq) :
    O.subdivideVertexEmbed m (O.vertexMk a) = (O.subdivide m).vertexMk (a, -1, -1) := rfl

/-- Injectivity of the corner vertex embedding `O.subdivideVertexEmbed m`. -/
theorem subdivideVertexEmbed_injective (O : Origami Sq) (m : ℕ) :
    Function.Injective (O.subdivideVertexEmbed m) := by
  intro v₁ v₂ h
  obtain ⟨a₁, rfl⟩ := O.vertexMk_surjective v₁
  obtain ⟨a₂, rfl⟩ := O.vertexMk_surjective v₂
  simp only [subdivideVertexEmbed_vertexMk, vertexMk_eq_iff] at h ⊢
  rcases h with ⟨k, hk⟩
  rw [cornerPerm_subdivide_zpow_apply] at hk
  exact ⟨k, by simpa using congrArg Prod.fst hk⟩

private lemma minimalPeriod_cornerPerm_subdivide_corner (O : Origami Sq) (m : ℕ) (a : Sq) :
    Function.minimalPeriod (O.subdivide m).cornerPerm (a, (-1 : ZMod m), (-1 : ZMod m)) =
      Function.minimalPeriod O.cornerPerm a := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast, (O.subdivide m).cornerPerm.minimalPeriod_dvd_iff_zpow_eq,
      cornerPerm_subdivide_zpow_apply, zpow_natCast, O.cornerPerm.pow_minimalPeriod]
    simp
  · rw [← Int.natCast_dvd_natCast, O.cornerPerm.minimalPeriod_dvd_iff_zpow_eq]
    have hp := (O.subdivide m).cornerPerm.pow_minimalPeriod (a, (-1 : ZMod m), (-1 : ZMod m))
    rw [← zpow_natCast, cornerPerm_subdivide_zpow_apply] at hp
    simpa using congrArg Prod.fst hp

/-- `O.subdivideVertexEmbed m` preserves vertex ramification indices for every
$m \in \mathbb{N}$. -/
@[simp, grind =]
theorem vertexRamification_subdivideVertexEmbed (O : Origami Sq) (m : ℕ) (v : O.Vertices) :
    (O.subdivide m).vertexRamification (O.subdivideVertexEmbed m v) = O.vertexRamification v := by
  obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
  rw [subdivideVertexEmbed_vertexMk, vertexRamification_vertexMk, vertexRamification_vertexMk,
    minimalPeriod_cornerPerm_subdivide_corner]

/-- `O.subdivideVertexEmbed m` preserves Abelian differential zero orders for every
$m \in \mathbb{N}$. -/
@[simp, grind =]
theorem vertexZeroOrder_subdivideVertexEmbed (O : Origami Sq) (m : ℕ) (v : O.Vertices) :
    (O.subdivide m).vertexZeroOrder (O.subdivideVertexEmbed m v) = O.vertexZeroOrder v := by
  rw [vertexZeroOrder_def, vertexZeroOrder_def, vertexRamification_subdivideVertexEmbed]

/-- Every non-corner subsquare `(a, i, j)` with `(i, j) ≠ (-1, -1)` has minimal period $1$ under
`(O.subdivide m).cornerPerm`. -/
@[simp, grind =]
lemma minimalPeriod_cornerPerm_subdivide_of_ne (O : Origami Sq) (m : ℕ) (a : Sq) {i j : ZMod m}
    (h : (i, j) ≠ (-1, -1)) :
    Function.minimalPeriod (O.subdivide m).cornerPerm (a, i, j) = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (O.cornerPerm_subdivide_of_ne m a h)

/-- Every non-corner subsquare `(a, i, j)` with `(i, j) ≠ (-1, -1)` has vertex ramification index
$1$ in `O.subdivide m`. -/
@[grind =]
theorem vertexRamification_subdivide_of_ne (O : Origami Sq) (m : ℕ) (a : Sq) {i j : ZMod m}
    (h : (i, j) ≠ (-1, -1)) :
    (O.subdivide m).vertexRamification ((O.subdivide m).vertexMk (a, i, j)) = 1 := by
  rw [vertexRamification_vertexMk, O.minimalPeriod_cornerPerm_subdivide_of_ne m a h]

/-- Every non-corner subsquare `(a, i, j)` with `(i, j) ≠ (-1, -1)` has vertex zero order $0$ in
`O.subdivide m`. -/
@[grind =]
theorem vertexZeroOrder_subdivide_of_ne (O : Origami Sq) (m : ℕ) (a : Sq) {i j : ZMod m}
    (h : (i, j) ≠ (-1, -1)) :
    (O.subdivide m).vertexZeroOrder ((O.subdivide m).vertexMk (a, i, j)) = 0 := by
  rw [vertexZeroOrder_def, O.vertexRamification_subdivide_of_ne m a h]

/-- Inverse classification map on subdivided vertices, distinguishing corner vertices
`(-1, -1)` from interior subsquare vertices. -/
def subdivideVerticesInvFun (O : Origami Sq) (m : ℕ) (v : (O.subdivide m).Vertices) :
    O.Vertices ⊕ {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)} :=
  Quotient.liftOn v
    (fun p ↦ if hp : p.2 = (-1, -1) then Sum.inl (O.vertexMk p.1) else Sum.inr ⟨p, hp⟩)
    fun ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ h ↦ by
      rcases ((O.subdivide m).vertexMk_eq_iff (a₁, i₁, j₁) (a₂, i₂, j₂)).mp (Quotient.sound h)
        with ⟨k, hk⟩
      rw [cornerPerm_subdivide_zpow_apply] at hk
      by_cases h₁ : (i₁, j₁) = (-1, -1)
      · have h₂ : (i₂, j₂) = (-1, -1) := (congrArg Prod.snd hk).symm.trans h₁
        have h₁' : i₁ = -1 ∧ j₁ = -1 := Prod.mk.inj h₁
        simp only [h₂, h₁', and_self, ↓reduceDIte, ↓reduceIte, Sum.inl.injEq] at hk ⊢
        exact (O.vertexMk_eq_iff a₁ a₂).mpr ⟨k, congrArg Prod.fst hk⟩
      · have h₂ : (i₂, j₂) ≠ (-1, -1) := fun h₂ ↦ h₁ ((congrArg Prod.snd hk).trans h₂)
        have hn₁ : ¬ (i₁ = -1 ∧ j₁ = -1) := fun h' ↦ h₁ (Prod.ext h'.1 h'.2)
        simp only [h₁, h₂, hn₁, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq, Subtype.mk.injEq] at hk ⊢
        exact hk

/-- Evaluation of `O.subdivideVerticesInvFun m` on a subdivided vertex class. -/
@[simp, grind =]
lemma subdivideVerticesInvFun_vertexMk (O : Origami Sq) (m : ℕ)
    (p : Sq × ZMod m × ZMod m) :
    O.subdivideVerticesInvFun m ((O.subdivide m).vertexMk p) =
      if hp : p.2 = (-1, -1) then Sum.inl (O.vertexMk p.1) else Sum.inr ⟨p, hp⟩ := rfl

/-- Canonical disjoint-union equivalence between
`O.Vertices ⊕ {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)}` and `(O.subdivide m).Vertices`. -/
def subdivideVerticesEquiv (O : Origami Sq) (m : ℕ) :
    O.Vertices ⊕ {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)} ≃ (O.subdivide m).Vertices where
  toFun := Sum.elim (O.subdivideVertexEmbed m) (fun x ↦ (O.subdivide m).vertexMk x.1)
  invFun := O.subdivideVerticesInvFun m
  left_inv s := by
    rcases s with v | ⟨⟨a, i, j⟩, hp⟩
    · obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
      simp [subdivideVerticesInvFun_vertexMk]
    · simp [subdivideVerticesInvFun_vertexMk, hp]
  right_inv v := by
    obtain ⟨⟨a, i, j⟩, rfl⟩ := (O.subdivide m).vertexMk_surjective v
    by_cases hp : (i, j) = (-1, -1)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp [subdivideVerticesInvFun_vertexMk]
    · simp [subdivideVerticesInvFun_vertexMk, hp]

/-- Definitional formula for the forward map of `O.subdivideVerticesEquiv m`. -/
lemma subdivideVerticesEquiv_def (O : Origami Sq) (m : ℕ) :
    (O.subdivideVerticesEquiv m :
        O.Vertices ⊕ {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)} → (O.subdivide m).Vertices) =
      Sum.elim (O.subdivideVertexEmbed m) (fun x ↦ (O.subdivide m).vertexMk x.1) := rfl

/-- Evaluation of `O.subdivideVerticesEquiv m` on the left summand `O.Vertices`. -/
@[simp, grind =]
lemma subdivideVerticesEquiv_inl (O : Origami Sq) (m : ℕ) (v : O.Vertices) :
    O.subdivideVerticesEquiv m (Sum.inl v) = O.subdivideVertexEmbed m v := rfl

/-- Evaluation of `O.subdivideVerticesEquiv m` on the right summand of interior subsquares. -/
@[simp, grind =]
lemma subdivideVerticesEquiv_inr (O : Origami Sq) (m : ℕ)
    (x : {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)}) :
    O.subdivideVerticesEquiv m (Sum.inr x) = (O.subdivide m).vertexMk x.1 := rfl

/-- Inverse evaluation of `O.subdivideVerticesEquiv m` at a corner vertex `[(a, -1, -1)]`. -/
@[simp, grind =]
lemma subdivideVerticesEquiv_symm_vertexMk_corner (O : Origami Sq) (m : ℕ) (a : Sq) :
    (O.subdivideVerticesEquiv m).symm ((O.subdivide m).vertexMk (a, -1, -1)) =
      Sum.inl (O.vertexMk a) := by
  change O.subdivideVerticesInvFun m ((O.subdivide m).vertexMk (a, -1, -1)) =
    Sum.inl (O.vertexMk a)
  simp [subdivideVerticesInvFun_vertexMk]

/-- Inverse evaluation of `O.subdivideVerticesEquiv m` at a non-corner vertex `[(a, i, j)]`. -/
@[simp, grind =]
lemma subdivideVerticesEquiv_symm_vertexMk_of_ne (O : Origami Sq) (m : ℕ) (a : Sq)
    {i j : ZMod m} (hp : (i, j) ≠ (-1, -1)) :
    (O.subdivideVerticesEquiv m).symm ((O.subdivide m).vertexMk (a, i, j)) =
      Sum.inr ⟨(a, i, j), hp⟩ := by
  change O.subdivideVerticesInvFun m ((O.subdivide m).vertexMk (a, i, j)) =
    Sum.inr ⟨(a, i, j), hp⟩
  simp [subdivideVerticesInvFun_vertexMk, hp]

end Subdivision

section SubdivisionConnectednessAndGenus

variable {Sq : Type*}

private lemma natCast_succ_ne_zero_of_lt {m k : ℕ} (hk : k + 1 < m) :
    (k : ZMod m) + 1 ≠ 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos k) hdvd) (by omega)

private lemma subdivide_σa_pow_zero (O : Origami Sq) (m k : ℕ) (hk : k < m)
    (a : Sq) (i : ZMod m) :
    ((O.subdivide m).σa ^ k) (a, i, 0) = (a, i, (k : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk), subdivide_σa_apply]
    simp [natCast_succ_ne_zero_of_lt hk]

private lemma subdivide_σb_pow_zero (O : Origami Sq) (m k : ℕ) (hk : k < m)
    (a : Sq) (j : ZMod m) :
    ((O.subdivide m).σb ^ k) (a, 0, j) = (a, (k : ZMod m), j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk), subdivide_σb_apply]
    simp [natCast_succ_ne_zero_of_lt hk]

private lemma subdivide_σa_pow_m (O : Origami Sq) (m : ℕ) [NeZero m] (a : Sq) :
    ((O.subdivide m).σa ^ m) (a, 0, 0) = (O.σa a, 0, 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [pow_succ', Equiv.Perm.mul_apply,
    subdivide_σa_pow_zero O (k + 1) k (Nat.lt_succ_self k) a 0, subdivide_σa_apply]
  have hz : (k : ZMod (k + 1)) + 1 = 0 := by
    calc (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (k + 1)
  simp [hz]

private lemma subdivide_σb_pow_m (O : Origami Sq) (m : ℕ) [NeZero m] (a : Sq) :
    ((O.subdivide m).σb ^ m) (a, 0, 0) = (O.σb a, 0, 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [pow_succ', Equiv.Perm.mul_apply,
    subdivide_σb_pow_zero O (k + 1) k (Nat.lt_succ_self k) a 0, subdivide_σb_apply]
  have hz : (k : ZMod (k + 1)) + 1 = 0 := by
    calc (k : ZMod (k + 1)) + 1 = ((k + 1 : ℕ) : ZMod (k + 1)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (k + 1)
  simp [hz]

/-- For positive $m$ (`[NeZero m]`), `(O.subdivide m).IsConnected` holds if and only if
`O.IsConnected` holds. -/
@[grind =]
theorem isConnected_subdivide_iff (O : Origami Sq) (m : ℕ) [NeZero m] :
    (O.subdivide m).IsConnected ↔ O.IsConnected := by
  rw [isConnected_iff, isConnected_iff]
  constructor
  · rintro ⟨⟨a₀, i₀, j₀⟩, htrans⟩
    have horb : ∀ {g : Equiv.Perm (Sq × ZMod m × ZMod m)},
        g ∈ (O.subdivide m).monodromySubgroup →
        ∀ p : Sq × ZMod m × ZMod m, ∃ h ∈ O.monodromySubgroup, h p.1 = (g p).1 := by
      intro g hg
      rw [monodromySubgroup_def] at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro ⟨b, i, j⟩
        rcases hx with rfl | rfl
        · by_cases hj : j + 1 = 0
          · exact ⟨O.σa, O.σa_mem_monodromySubgroup, by simp [hj]⟩
          · exact ⟨1, Subgroup.one_mem O.monodromySubgroup, by simp [hj]⟩
        · by_cases hi : i + 1 = 0
          · exact ⟨O.σb, O.σb_mem_monodromySubgroup, by simp [hi]⟩
          · exact ⟨1, Subgroup.one_mem O.monodromySubgroup, by simp [hi]⟩
      | one => exact fun p ↦ ⟨1, Subgroup.one_mem O.monodromySubgroup, rfl⟩
      | mul x y hx hy ihx ihy =>
        intro p
        rcases ihy p with ⟨hy', hmy, heqy⟩
        rcases ihx (y p) with ⟨hx', hmx, heqx⟩
        exact ⟨hx' * hy', Subgroup.mul_mem O.monodromySubgroup hmx hmy, by simp [heqy, heqx]⟩
      | inv x hx ihx =>
        intro p
        rcases ihx (x⁻¹ p) with ⟨hx', hmx, heqx⟩
        exact ⟨hx'⁻¹, Subgroup.inv_mem O.monodromySubgroup hmx,
          hx'.injective (by simpa using heqx.symm)⟩
    refine ⟨⟨a₀⟩, ⟨fun a₁ a₂ ↦ ?_⟩⟩
    obtain ⟨⟨g, hg⟩, hgp⟩ := htrans.exists_smul_eq (a₁, 0, 0) (a₂, 0, 0)
    rcases horb hg (a₁, 0, 0) with ⟨h, hm, heq⟩
    change g (a₁, 0, 0) = (a₂, 0, 0) at hgp
    rw [hgp] at heq
    exact ⟨⟨h, hm⟩, heq⟩
  · rintro ⟨⟨a₀⟩, htrans⟩
    refine ⟨⟨(a₀, 0, 0)⟩, ⟨fun ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩ ↦ ?_⟩⟩
    have hgrid : ∀ (a : Sq) (i j : ZMod m),
        ∃ g ∈ (O.subdivide m).monodromySubgroup, g (a, 0, 0) = (a, i, j) := fun a i j ↦ by
      refine ⟨(O.subdivide m).σb ^ i.val * (O.subdivide m).σa ^ j.val,
        Subgroup.mul_mem (O.subdivide m).monodromySubgroup
          (Subgroup.pow_mem (O.subdivide m).monodromySubgroup
            (O.subdivide m).σb_mem_monodromySubgroup i.val)
          (Subgroup.pow_mem (O.subdivide m).monodromySubgroup
            (O.subdivide m).σa_mem_monodromySubgroup j.val), ?_⟩
      rw [Equiv.Perm.mul_apply, subdivide_σa_pow_zero O m j.val j.val_lt a 0,
        subdivide_σb_pow_zero O m i.val i.val_lt a (j.val : ZMod m), ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    have hbase : ∀ {h : Equiv.Perm Sq}, h ∈ O.monodromySubgroup →
        ∀ a : Sq, ∃ g ∈ (O.subdivide m).monodromySubgroup, g (a, 0, 0) = (h a, 0, 0) := by
      intro h hh
      rw [monodromySubgroup_def] at hh
      induction hh using Subgroup.closure_induction with
      | mem x hx =>
        intro a
        rcases hx with rfl | rfl
        · exact ⟨(O.subdivide m).σa ^ m,
            Subgroup.pow_mem (O.subdivide m).monodromySubgroup
              (O.subdivide m).σa_mem_monodromySubgroup m,
            subdivide_σa_pow_m O m a⟩
        · exact ⟨(O.subdivide m).σb ^ m,
            Subgroup.pow_mem (O.subdivide m).monodromySubgroup
              (O.subdivide m).σb_mem_monodromySubgroup m,
            subdivide_σb_pow_m O m a⟩
      | one => exact fun a ↦ ⟨1, Subgroup.one_mem (O.subdivide m).monodromySubgroup, rfl⟩
      | mul x y hx hy ihx ihy =>
        intro a
        rcases ihy a with ⟨gy, hmy, heqy⟩
        rcases ihx (y a) with ⟨gx, hmx, heqx⟩
        exact ⟨gx * gy, Subgroup.mul_mem (O.subdivide m).monodromySubgroup hmx hmy,
          by rw [Equiv.Perm.mul_apply, heqy, heqx]; rfl⟩
      | inv x hx ihx =>
        intro a
        rcases ihx (x⁻¹ a) with ⟨gx, hmx, heqx⟩
        exact ⟨gx⁻¹, Subgroup.inv_mem (O.subdivide m).monodromySubgroup hmx,
          gx.injective (by simpa using heqx.symm)⟩
    obtain ⟨⟨h, hh⟩, rfl⟩ := htrans.exists_smul_eq a₁ a₂
    rcases hgrid a₁ i₁ j₁ with ⟨g₁, hg₁, hp₁⟩
    rcases hbase hh a₁ with ⟨g₀, hg₀, hp₀⟩
    rcases hgrid (h a₁) i₂ j₂ with ⟨g₂, hg₂, hp₂⟩
    refine ⟨⟨g₂ * g₀ * g₁⁻¹,
      Subgroup.mul_mem (O.subdivide m).monodromySubgroup
        (Subgroup.mul_mem (O.subdivide m).monodromySubgroup hg₂ hg₀)
        (Subgroup.inv_mem (O.subdivide m).monodromySubgroup hg₁)⟩, ?_⟩
    change g₂ (g₀ (g₁⁻¹ (a₁, i₁, j₁))) = (h a₁, i₂, j₂)
    have hp₁' : g₁⁻¹ (a₁, i₁, j₁) = (a₁, 0, 0) := g₁.injective (by simp [hp₁])
    rw [hp₁', hp₀, hp₂]

/-- Convenience form of `isConnected_subdivide_iff` under `0 < m`. -/
theorem isConnected_subdivide_iff_of_pos (O : Origami Sq) {m : ℕ} (hm : 0 < m) :
    (O.subdivide m).IsConnected ↔ O.IsConnected := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact O.isConnected_subdivide_iff m

/-- For a finite origami $O$ and positive $m$ (`[NeZero m]`),
$|V(O^{(m)})| = |V(O)| + |\mathrm{Sq}| (m^2 - 1)$. -/
theorem card_vertices_subdivide [Fintype Sq] (O : Origami Sq) (m : ℕ) [NeZero m] :
    Fintype.card (O.subdivide m).Vertices =
      Fintype.card O.Vertices + Fintype.card Sq * (m ^ 2 - 1) := by
  classical
  rw [← Fintype.card_congr (O.subdivideVerticesEquiv m), Fintype.card_sum]
  congr 1
  have heq : {x : Sq × ZMod m × ZMod m // x.2 ≠ (-1, -1)} ≃
      Sq × {q : ZMod m × ZMod m // q ≠ (-1, -1)} :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun ⟨⟨a, i, j⟩, h⟩ ↦ rfl
      right_inv := fun ⟨a, ⟨⟨i, j⟩, h⟩⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_prod, ZMod.card, ← sq,
    Fintype.card_unique (α := {q : ZMod m × ZMod m // q = (-1, -1)})]

/-- Convenience form of `card_vertices_subdivide` under `0 < m` (with `[Finite (ZMod m)]`). -/
theorem card_vertices_subdivide_of_pos [Fintype Sq] (O : Origami Sq) {m : ℕ} [Finite (ZMod m)]
    (hm : 0 < m) :
    Fintype.card (O.subdivide m).Vertices =
      Fintype.card O.Vertices + Fintype.card Sq * (m ^ 2 - 1) := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  convert O.card_vertices_subdivide m

/-- Subdividing each square of any finite origami $O$ into an $m \times m$ grid ($m > 0$) preserves
its topological genus: $g(O^{(m)}) = g(O)$ (for both empty and nonempty `Sq`). -/
@[simp, grind =]
theorem genus_subdivide [Fintype Sq] (O : Origami Sq) (m : ℕ) [NeZero m] :
    (O.subdivide m).genus = O.genus := by
  by_cases hempty : IsEmpty Sq
  · simp
  · have hne : Nonempty Sq := not_isEmpty_iff.mp hempty
    have hm : 1 ≤ m ^ 2 := by
      rw [sq]
      exact Nat.mul_pos (NeZero.pos m) (NeZero.pos m)
    have hle := O.card_vertices_le_card
    rw [genus_of_nonempty, genus_of_nonempty, O.card_vertices_subdivide m,
      Fintype.card_prod, Fintype.card_prod, ZMod.card, ← sq]
    have hsub : Fintype.card Sq * m ^ 2 -
        (Fintype.card O.Vertices + Fintype.card Sq * (m ^ 2 - 1)) =
        Fintype.card Sq - Fintype.card O.Vertices := by
      have hexp : Fintype.card Sq * m ^ 2 =
          Fintype.card Sq * (m ^ 2 - 1) + Fintype.card Sq := by
        rcases Nat.exists_eq_add_of_le hm with ⟨k, hk⟩
        rw [hk, Nat.add_sub_cancel_left, Nat.mul_add, Nat.mul_one, add_comm]
      omega
    rw [hsub]

/-- Convenience form of `genus_subdivide` under `0 < m` (with `[Fintype (ZMod m)]`). -/
theorem genus_subdivide_of_pos [Fintype Sq] (O : Origami Sq) {m : ℕ} [Fintype (ZMod m)]
    (hm : 0 < m) :
    (O.subdivide m).genus = O.genus := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  convert O.genus_subdivide m

end SubdivisionConnectednessAndGenus

end Origami

end Dynamics
