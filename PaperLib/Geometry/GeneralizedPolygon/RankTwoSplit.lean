module

public import PaperLib.Geometry.GeneralizedPolygon.RankTwoBuilding
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# Split Rank-Two $(B, N)$-Pairs Over Arbitrary Fields

Constructs rank-two spherical Tits systems (`TauCeti.TitsSystem`) and thick generalized `m`-gons
(`Configuration.IsGeneralizedPolygon`) from linear monomial-and-unipotent matrix subgroups inside
`GL (Fin d) K` over any nontrivial commutative ring `K` (including `𝔽₂`, where `diagonalTorus`
is trivial and its normalizer equals all of `GL`).

## Main declarations

- `Matrix.GeneralLinearGroup.monomialGroup`, `Matrix.GeneralLinearGroup.mem_monomialGroup_iff`,
  `Matrix.GeneralLinearGroup.mem_monomialGroup_iff_forall_row`,
  `Matrix.GeneralLinearGroup.diagGL_mem_monomialGroup`,
  `Matrix.GeneralLinearGroup.permutationGL_mem_monomialGroup`,
  `Matrix.GeneralLinearGroup.diagonalTorus_le_monomialGroup`,
  `Matrix.GeneralLinearGroup.monomialPerm`,
  `Matrix.GeneralLinearGroup.monomialPerm_diagGL_mul_permutationGL`,
  `Matrix.GeneralLinearGroup.monomialPerm_permutationGL`,
  `Matrix.GeneralLinearGroup.monomialPerm_diagGL`,
  `Matrix.GeneralLinearGroup.mem_diagonalTorus_iff_monomialPerm_eq_one`,
  `Matrix.GeneralLinearGroup.mem_diagonalTorus_of_mem_monomialGroup`: the monomial subgroup of
  `GL ι K`, its permutation homomorphism `monomialPerm` without `[Nontrivial Kˣ]`, and the
  diagonal intersection property `monomialGroup ⊓ upperTriangularGroup = diagonalTorus`.
- `Configuration.alternatingLeft`, `Configuration.alternatingLeft_def`,
  `Configuration.alternatingLeft_zero`, `Configuration.alternatingLeft_succ`,
  `Configuration.rankTwoSplitSubgroup`, `Configuration.rankTwoSplitSubgroup_def`,
  `Configuration.rankTwoSplitTitsSystemOfBorel`,
  `Configuration.rankTwoSplitTitsSystemOfBorel_exists_simple_pair`,
  `Configuration.exists_isGeneralizedPolygon_of_rankTwoSplitOfBorel`,
  `Configuration.rankTwoSplitTitsSystem`,
  `Configuration.exists_isGeneralizedPolygon_of_rankTwoSplit`: construction of a rank-two
  spherical Tits system of Coxeter parameter `m ≥ 3` and thick generalized `m`-gon of polygon
  order `(Nat.card U₂, Nat.card U₁)` from explicit generators `n₁, n₂`, torus `H₀`, and
  unipotent root-factorization subgroups `(U₀, U₁, U₂, U₁', U₂')`.
-/

public section

open scoped Pointwise

universe u

namespace Matrix
namespace GeneralLinearGroup

section MonomialGroup

open TauCeti

/-- The **monomial subgroup** of `GL ι K`: invertible matrices factoring as `diagGL d *
permutationGL σ` (equivalently, matrices with at most one nonzero entry per row). Unlike the
diagonal-torus normalizer, this remains well-behaved over `𝔽₂`. -/
def monomialGroup (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Type*) [Semiring K] :
    Subgroup (GL ι K) where
  carrier := {g | ∃ (d : ι → Kˣ) (σ : Equiv.Perm ι), g = diagGL d * permutationGL (k := K) σ}
  mul_mem' := by
    rintro g₁ g₂ ⟨d₁, σ₁, rfl⟩ ⟨d₂, σ₂, rfl⟩
    refine ⟨fun i ↦ d₁ i * d₂ (σ₁⁻¹ i), σ₁ * σ₂, ?_⟩
    have hmove : permutationGL (k := K) σ₁ * diagGL d₂ =
        diagGL (fun i ↦ d₂ (σ₁⁻¹ i)) * permutationGL (k := K) σ₁ :=
      mul_diagGL_of_coe_eq_permMatrix (permutationGL (k := K) σ₁) σ₁⁻¹
        (permutationGL_coe σ₁) d₂
    rw [mul_assoc, ← mul_assoc (permutationGL (k := K) σ₁), hmove,
      ← mul_assoc (diagGL d₁), ← mul_assoc (diagGL d₁), ← map_mul,
      mul_assoc _ (permutationGL (k := K) σ₁), ← map_mul]
    rfl
  one_mem' := ⟨1, 1, by simp⟩
  inv_mem' := by
    rintro g ⟨d, σ, rfl⟩
    refine ⟨fun i ↦ (d (σ i))⁻¹, σ⁻¹, ?_⟩
    have hmove : permutationGL (k := K) σ⁻¹ * diagGL d⁻¹ =
        diagGL (d⁻¹ ∘ σ) * permutationGL (k := K) σ⁻¹ :=
      mul_diagGL_of_coe_eq_permMatrix (permutationGL (k := K) σ⁻¹) σ
        (by rw [permutationGL_coe, inv_inv]) d⁻¹
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, hmove]
    rfl

/-- Membership in `monomialGroup ι K` unfolds to `∃ d σ, g = diagGL d * permutationGL σ`. -/
theorem mem_monomialGroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    {g : GL ι K} :
    g ∈ monomialGroup ι K ↔
      ∃ (d : ι → Kˣ) (σ : Equiv.Perm ι), g = diagGL d * permutationGL (k := K) σ :=
  Iff.rfl

/-- An invertible matrix over a semiring belongs to `monomialGroup ι K` iff each row has at most
one nonzero entry. -/
theorem mem_monomialGroup_iff_forall_row {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}
    [Semiring K] {g : GL ι K} :
    g ∈ monomialGroup ι K ↔
      ∀ i j l, (g : Matrix ι ι K) i j ≠ 0 → (g : Matrix ι ι K) i l ≠ 0 → j = l := by
  refine ⟨?_, exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero⟩
  rintro ⟨d, σ, rfl⟩ i j l hj hl
  simp only [Units.val_mul, diagGL_coe, permutationGL_coe, Matrix.diagonal_mul,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at hj hl
  have h1 : σ j = i := by
    by_contra hne
    simp [Equiv.symm_apply_eq, Ne.symm hne] at hj
  have h2 : σ l = i := by
    by_contra hne
    simp [Equiv.symm_apply_eq, Ne.symm hne] at hl
  exact σ.injective (h1.trans h2.symm)

/-- Every diagonal invertible matrix belongs to `monomialGroup`. -/
@[simp]
theorem diagGL_mem_monomialGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    (d : ι → Kˣ) : diagGL d ∈ monomialGroup ι K :=
  ⟨d, 1, by simp⟩

/-- Every permutation matrix belongs to `monomialGroup`. -/
@[simp]
theorem permutationGL_mem_monomialGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}
    [Semiring K] (σ : Equiv.Perm ι) : permutationGL (k := K) σ ∈ monomialGroup ι K :=
  ⟨1, σ, by simp⟩

/-- The diagonal torus of `GL (Fin d) K` is contained in `monomialGroup (Fin d) K`. -/
theorem diagonalTorus_le_monomialGroup {d : ℕ} {K : Type*} [Semiring K] :
    diagonalTorus K d ≤ monomialGroup (Fin d) K := by
  intro g hg
  obtain ⟨t, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hg
  exact diagGL_mem_monomialGroup t

private theorem permutation_eq_of_diagGL_mul_permutationGL_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : Type*} [Semiring K] [Nontrivial K] {d e : ι → Kˣ}
    {σ τ : Equiv.Perm ι}
    (h : diagGL d * permutationGL (k := K) σ = diagGL e * permutationGL (k := K) τ) :
    σ = τ := by
  apply Equiv.ext
  intro j
  by_contra hj
  have hentry := congrArg (fun x : GL ι K ↦ (x : Matrix ι ι K) (σ j) j) h
  simp only [Units.val_mul, diagGL_coe, permutationGL_coe, Matrix.diagonal_mul] at hentry
  have hleft : (σ⁻¹.permMatrix K) (σ j) j = 1 := by simp [Equiv.Perm.permMatrix]
  have hright : (τ⁻¹.permMatrix K) (σ j) j = 0 := by
    simp [Equiv.Perm.permMatrix, Equiv.symm_apply_eq, hj]
  rw [hleft, hright, mul_one, mul_zero] at hentry
  exact Units.ne_zero (d (σ j)) hentry

/-- The coordinate permutation associated to a monomial matrix over a nontrivial semiring (in
particular, over any field including `𝔽₂`). -/
noncomputable def monomialPerm {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    [Nontrivial K] : monomialGroup ι K →* Equiv.Perm ι where
  toFun g := Classical.choose (Classical.choose_spec g.2)
  map_one' := by
    apply permutation_eq_of_diagGL_mul_permutationGL_eq (K := K)
      (d := Classical.choose (1 : monomialGroup ι K).2) (e := 1)
    rw [← Classical.choose_spec (Classical.choose_spec (1 : monomialGroup ι K).2)]
    simp
  map_mul' g₁ g₂ := by
    let d₁ := Classical.choose g₁.2
    let σ₁ := Classical.choose (Classical.choose_spec g₁.2)
    have h₁ : (g₁ : GL ι K) = diagGL d₁ * permutationGL (k := K) σ₁ :=
      Classical.choose_spec (Classical.choose_spec g₁.2)
    let d₂ := Classical.choose g₂.2
    let σ₂ := Classical.choose (Classical.choose_spec g₂.2)
    have h₂ : (g₂ : GL ι K) = diagGL d₂ * permutationGL (k := K) σ₂ :=
      Classical.choose_spec (Classical.choose_spec g₂.2)
    have hmove : permutationGL (k := K) σ₁ * diagGL d₂ =
        diagGL (fun i ↦ d₂ (σ₁⁻¹ i)) * permutationGL (k := K) σ₁ :=
      mul_diagGL_of_coe_eq_permMatrix (permutationGL (k := K) σ₁) σ₁⁻¹
        (permutationGL_coe σ₁) d₂
    have hmul : ((g₁ * g₂ : monomialGroup ι K) : GL ι K) =
        diagGL (fun i ↦ d₁ i * d₂ (σ₁⁻¹ i)) * permutationGL (k := K) (σ₁ * σ₂) := by
      change (g₁ : GL ι K) * (g₂ : GL ι K) = _
      rw [h₁, h₂, mul_assoc, ← mul_assoc (permutationGL (k := K) σ₁), hmove,
        ← mul_assoc (diagGL d₁), ← mul_assoc (diagGL d₁), ← map_mul,
        mul_assoc _ (permutationGL (k := K) σ₁), ← map_mul]
      rfl
    apply permutation_eq_of_diagGL_mul_permutationGL_eq (K := K)
      (d := Classical.choose (g₁ * g₂).2) (e := fun i ↦ d₁ i * d₂ (σ₁⁻¹ i))
    exact (Classical.choose_spec (Classical.choose_spec (g₁ * g₂).2)).symm.trans hmul

/-- Evaluation of `monomialPerm` on an explicit `diagGL d * permutationGL σ` factorization. -/
@[simp]
theorem monomialPerm_diagGL_mul_permutationGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Semiring K] [Nontrivial K] (d : ι → Kˣ) (σ : Equiv.Perm ι)
    (hmem : diagGL d * permutationGL (k := K) σ ∈ monomialGroup ι K :=
      mem_monomialGroup_iff.mpr ⟨d, σ, rfl⟩) :
    monomialPerm ⟨diagGL d * permutationGL (k := K) σ, hmem⟩ = σ :=
  permutation_eq_of_diagGL_mul_permutationGL_eq (K := K)
    (Classical.choose_spec (Classical.choose_spec hmem)).symm

/-- `monomialPerm` evaluates on a permutation matrix to the original permutation. -/
@[simp]
theorem monomialPerm_permutationGL {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    [Nontrivial K] (σ : Equiv.Perm ι) :
    monomialPerm ⟨permutationGL (k := K) σ, permutationGL_mem_monomialGroup σ⟩ = σ := by
  have h := monomialPerm_diagGL_mul_permutationGL (K := K) 1 σ
  simpa only [map_one, one_mul] using h

/-- `monomialPerm` sends every diagonal matrix to `1`. -/
@[simp]
theorem monomialPerm_diagGL {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Semiring K]
    [Nontrivial K] (d : ι → Kˣ) :
    monomialPerm ⟨diagGL d, diagGL_mem_monomialGroup d⟩ = 1 := by
  have h := monomialPerm_diagGL_mul_permutationGL (K := K) d 1
  simpa only [map_one, mul_one] using h

/-- A monomial matrix has trivial `monomialPerm` iff it lies in the diagonal torus. -/
theorem mem_diagonalTorus_iff_monomialPerm_eq_one {d : ℕ} {K : Type*} [Semiring K] [Nontrivial K]
    (g : monomialGroup (Fin d) K) :
    (g : GL (Fin d) K) ∈ diagonalTorus K d ↔ monomialPerm g = 1 := by
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hg
    have hg' : g = ⟨diagGL t, diagGL_mem_monomialGroup t⟩ := Subtype.ext ht.symm
    rw [hg', monomialPerm_diagGL]
  · intro h1
    have hfac := Classical.choose_spec (Classical.choose_spec g.2)
    change (g : GL (Fin d) K) = diagGL (Classical.choose g.2) *
      permutationGL (k := K) (monomialPerm g) at hfac
    rw [h1, map_one, mul_one] at hfac
    exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, hfac.symm⟩

/-- An upper-triangular monomial matrix over any nontrivial commutative ring lies in the diagonal
torus, without requiring `[Nontrivial Kˣ]`. -/
theorem mem_diagonalTorus_of_mem_monomialGroup {d : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {g : GL (Fin d) K} (hgM : g ∈ monomialGroup (Fin d) K)
    (hgU : g ∈ upperTriangularGroup (Fin d) K) : g ∈ diagonalTorus K d := by
  obtain ⟨t, σ, hfactor⟩ := hgM
  have hupper := UpperTriangularGroup.mem_iff.mp hgU
  have hle (i : Fin d) : σ i ≤ i := by
    by_contra h
    have hzero := hupper (lt_of_not_ge h)
    have hentry := congrArg (fun x : GL (Fin d) K ↦ (x : Matrix (Fin d) (Fin d) K) (σ i) i)
      hfactor
    rw [hzero] at hentry
    simp only [Units.val_mul, diagGL_coe, permutationGL_coe, Matrix.diagonal_mul] at hentry
    have hperm : (σ⁻¹.permMatrix K) (σ i) i = 1 := by simp [Equiv.Perm.permMatrix]
    rw [hperm, mul_one] at hentry
    exact Units.ne_zero (t (σ i)) hentry.symm
  have hσ : σ = 1 := by
    by_contra hne
    have hstrict : ∃ i ∈ Finset.univ, (σ i).val < i.val := by
      have hnot : ¬ ∀ i, σ i = i := fun h ↦ hne (Equiv.ext h)
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) fun hval ↦ hi (Fin.ext hval)⟩
    have hsum : (∑ i : Fin d, (σ i).val) = ∑ i : Fin d, i.val :=
      Equiv.sum_comp σ fun i : Fin d ↦ i.val
    have hsumlt : (∑ i : Fin d, (σ i).val) < ∑ i : Fin d, i.val :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) hstrict
    exact hsumlt.ne hsum
  rw [hσ, map_one, mul_one] at hfactor
  exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, hfactor.symm⟩

end MonomialGroup

end GeneralLinearGroup
end Matrix

namespace Configuration

open Matrix Matrix.GeneralLinearGroup TauCeti

section AlternatingWords

/-- Left-starting alternating product of length `k` in two monoid elements `a, b`. -/
@[expose]
def alternatingLeft {G : Type*} [Monoid G] (a b : G) : ℕ → G
  | 0 => 1
  | k + 1 => a * alternatingLeft b a k

/-- Unfolding lemma for `Configuration.alternatingLeft`. -/
lemma alternatingLeft_def {G : Type*} [Monoid G] (a b : G) :
    alternatingLeft a b = Nat.rec 1 (fun k _ ↦ a * alternatingLeft b a k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k _ => rfl

/-- Evaluation of `alternatingLeft` at `0`. -/
@[simp]
theorem alternatingLeft_zero {G : Type*} [Monoid G] (a b : G) :
    alternatingLeft a b 0 = 1 := rfl

/-- Evaluation of `alternatingLeft` at `k + 1`. -/
@[simp]
theorem alternatingLeft_succ {G : Type*} [Monoid G] (a b : G) (k : ℕ) :
    alternatingLeft a b (k + 1) = a * alternatingLeft b a k := rfl

private lemma alternatingLeft_even {G : Type*} [Monoid G] (a b : G) (r : ℕ) :
    alternatingLeft a b (2 * r) = (a * b) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, alternatingLeft_succ, alternatingLeft_succ,
      ih, pow_succ', ← mul_assoc]

private lemma alternatingLeft_odd {G : Type*} [Monoid G] (a b : G) (r : ℕ) :
    alternatingLeft a b (2 * r + 1) = (a * b) ^ r * a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega, alternatingLeft_succ, alternatingLeft_succ,
      ih, pow_succ', mul_assoc, mul_assoc]

end AlternatingWords

section SplitBNPairConstruction

private lemma mem_conj_smul_iff {G : Type*} [Group G] {H : Subgroup G} {g x : G} :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

private lemma subgroup_sup_eq_mul_set {E : Type*} [Group E] {H U : Subgroup E}
    (hnorm : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) :
    ((H ⊔ U : Subgroup E) : Set E) = (U : Set E) * (H : Set E) := by
  let M : Subgroup E :=
    { carrier := (U : Set E) * (H : Set E)
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, h₁, hh₁, rfl⟩ ⟨u₂, hu₂, h₂, hh₂, rfl⟩
        refine ⟨u₁ * (h₁ * u₂ * h₁⁻¹), U.mul_mem hu₁ (hnorm h₁ hh₁ u₂ hu₂),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by group⟩
      one_mem' := ⟨1, U.one_mem, 1, H.one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨u, hu, h, hh, rfl⟩
        refine ⟨h⁻¹ * u⁻¹ * h, ?_, h⁻¹, H.inv_mem hh, by group⟩
        have hmem := hnorm h⁻¹ (H.inv_mem hh) u⁻¹ (U.inv_mem hu)
        rw [inv_inv] at hmem
        exact hmem }
  have hH : H ≤ M := fun h hh ↦ ⟨1, U.one_mem, h, hh, one_mul h⟩
  have hU : U ≤ M := fun u hu ↦ ⟨u, hu, 1, H.one_mem, mul_one u⟩
  have hHM : H ⊔ U = M := le_antisymm (sup_le hH hU) fun x ⟨u, hu, h, hh, hx⟩ ↦
    hx ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_right hu) (Subgroup.mem_sup_left hh)
  rw [hHM]
  rfl

private lemma mem_sup_iff_exists_mul {E : Type*} [Group E] {H U : Subgroup E}
    (hnorm : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) {b : E} :
    b ∈ H ⊔ U ↔ ∃ u ∈ U, ∃ h ∈ H, b = u * h := by
  change b ∈ ((H ⊔ U : Subgroup E) : Set E) ↔ _
  rw [subgroup_sup_eq_mul_set hnorm, Set.mem_mul]
  exact ⟨fun ⟨u, hu, h, hh, hmul⟩ ↦ ⟨u, hu, h, hh, hmul.symm⟩,
    fun ⟨u, hu, h, hh, hmul⟩ ↦ ⟨u, hu, h, hh, hmul.symm⟩⟩

private lemma mem_sup_iff_exists_mul_left {E : Type*} [Group E] {H U : Subgroup E}
    (hnorm : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) {b : E} :
    b ∈ H ⊔ U ↔ ∃ h ∈ H, ∃ u ∈ U, b = h * u := by
  constructor
  · intro hb
    obtain ⟨u, hu, h, hh, hmul⟩ := (mem_sup_iff_exists_mul hnorm).mp (inv_mem hb)
    refine ⟨h⁻¹, H.inv_mem hh, u⁻¹, U.inv_mem hu, ?_⟩
    rw [← inv_inv b, hmul, _root_.mul_inv_rev]
  · rintro ⟨h, hh, u, hu, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hu)

private lemma subgroup_mul_swap {E : Type*} [Group E] {A B C : Subgroup E}
    (h : (A : Set E) * (B : Set E) = (C : Set E)) :
    (B : Set E) * (A : Set E) = (C : Set E) := by
  ext x
  constructor
  · rintro ⟨b, hb, a, ha, rfl⟩
    have hinv : a⁻¹ * b⁻¹ ∈ (C : Set E) := h ▸ ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, rfl⟩
    have hx : (a⁻¹ * b⁻¹)⁻¹ ∈ C := C.inv_mem hinv
    rw [_root_.mul_inv_rev, inv_inv, inv_inv] at hx
    exact hx
  · intro hx
    have hinv : x⁻¹ ∈ (A : Set E) * (B : Set E) := h.symm ▸ C.inv_mem hx
    rcases hinv with ⟨a, ha, b, hb, hab⟩
    refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    rw [← inv_inv x, ← hab, _root_.mul_inv_rev]

private lemma mem_normalizer_of_conj_inv {E : Type*} [Group E] {H : Subgroup E}
    {n : E} (hn_sq : n * n ∈ H) (hn_conj : ∀ h ∈ H, n * h * n⁻¹ ∈ H)
    {h : E} (hh : h ∈ H) : n⁻¹ * h * n ∈ H := by
  have heq : n⁻¹ * h * n = (n * n)⁻¹ * (n * h * n⁻¹) * (n * n) := by group
  rw [heq]
  exact H.mul_mem (H.mul_mem (H.inv_mem hn_sq) (hn_conj h hh)) hn_sq

private lemma normalizer_of_closure_generators {E : Type*} [Group E] {H : Subgroup E}
    {n₁ n₂ : E} (hn₁_sq : n₁ * n₁ ∈ H) (hn₂_sq : n₂ * n₂ ∈ H)
    (hn₁_conj : ∀ h ∈ H, n₁ * h * n₁⁻¹ ∈ H) (hn₂_conj : ∀ h ∈ H, n₂ * h * n₂⁻¹ ∈ H) :
    Subgroup.closure ((H : Set E) ∪ {n₁, n₂}) ≤ Subgroup.normalizer (H : Set E) := by
  rw [Subgroup.closure_le]
  intro x hx
  change x ∈ Subgroup.normalizer (H : Set E)
  rw [Subgroup.mem_normalizer_iff]
  rcases hx with hxH | rfl | rfl
  · exact fun h ↦
      ⟨fun hh ↦ H.mul_mem (H.mul_mem hxH hh) (H.inv_mem hxH),
       fun hh ↦
         (by group : x⁻¹ * (x * h * x⁻¹) * x = h) ▸
           H.mul_mem (H.mul_mem (H.inv_mem hxH) hh) hxH⟩
  · exact fun h ↦
      ⟨fun hh ↦ hn₁_conj h hh,
       fun hh ↦
         (by group : x⁻¹ * (x * h * x⁻¹) * x = h) ▸
           mem_normalizer_of_conj_inv hn₁_sq hn₁_conj hh⟩
  · exact fun h ↦
      ⟨fun hh ↦ hn₂_conj h hh,
       fun hh ↦
         (by group : x⁻¹ * (x * h * x⁻¹) * x = h) ▸
           mem_normalizer_of_conj_inv hn₂_sq hn₂_conj hh⟩

private lemma normal_subgroupOf_normalizer {E : Type*} [Group E] {H N : Subgroup E}
    (hN : N ≤ Subgroup.normalizer (H : Set E)) : (H.subgroupOf N).Normal :=
  ⟨fun {x} hx y ↦ by
    change ((y * x * y⁻¹ : N) : E) ∈ H
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hN y.2) (x : E)).mp hx⟩

private lemma alternatingLeft_swap_eq_quot {W' : Type*} [Group W'] {q₁ q₂ : W'}
    (hq₁ : q₁⁻¹ = q₁) (hq₂ : q₂⁻¹ = q₂) {m : ℕ} (hqm : (q₁ * q₂) ^ m = 1) :
    alternatingLeft q₁ q₂ m = alternatingLeft q₂ q₁ m := by
  apply eq_of_mul_inv_eq_one
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : m = 2 * r := by omega
    subst hm
    rw [alternatingLeft_even, alternatingLeft_even, ← inv_pow, _root_.mul_inv_rev, hq₁, hq₂,
      ← pow_add, show r + r = 2 * r by omega]
    exact hqm
  · subst hr
    rw [alternatingLeft_odd, alternatingLeft_odd, _root_.mul_inv_rev, hq₂, ← inv_pow,
      _root_.mul_inv_rev, hq₁, hq₂, mul_assoc, ← mul_assoc q₁ q₂, ← mul_assoc ((q₁ * q₂) ^ r),
      ← pow_succ, ← pow_add, show r + 1 + r = 2 * r + 1 by omega]
    exact hqm

private lemma pow_swap_mem_of_pow_mem {E : Type*} [Group E] {H : Subgroup E}
    {n₁ n₂ : E} (hn₁_sq : n₁ * n₁ ∈ H) (hn₂_sq : n₂ * n₂ ∈ H)
    (hn₁_conj : ∀ h ∈ H, n₁ * h * n₁⁻¹ ∈ H) (hn₂_conj : ∀ h ∈ H, n₂ * h * n₂⁻¹ ∈ H)
    {m : ℕ} (hm_rel : (n₁ * n₂) ^ m ∈ H) : (n₂ * n₁) ^ m ∈ H := by
  let N := Subgroup.closure ((H : Set E) ∪ {n₁, n₂})
  have hnormN : N ≤ Subgroup.normalizer (H : Set E) :=
    normalizer_of_closure_generators hn₁_sq hn₂_sq hn₁_conj hn₂_conj
  have : (H.subgroupOf N).Normal := normal_subgroupOf_normalizer hnormN
  let a₁ : N := ⟨n₁, Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩
  let a₂ : N := ⟨n₂, Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩
  let q₁ : N ⧸ H.subgroupOf N := QuotientGroup.mk a₁
  let q₂ : N ⧸ H.subgroupOf N := QuotientGroup.mk a₂
  have hq₁ : q₁⁻¹ = q₁ := by
    rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hn₁_sq
  have hq₂ : q₂⁻¹ = q₂ := by
    rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hn₂_sq
  have hqm : (q₁ * q₂) ^ m = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hm_rel
  have hqm' : (q₂ * q₁) ^ m = 1 := by
    have hinv : q₂ * q₁ = (q₁ * q₂)⁻¹ := by rw [_root_.mul_inv_rev, hq₁, hq₂]
    rw [hinv, inv_pow, hqm, inv_one]
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqm'
  exact hqm'

private lemma alternatingLeft_cover_of_dihedral {E : Type*} [Group E] {H : Subgroup E}
    {n₁ n₂ : E} (hn₁_sq : n₁ * n₁ ∈ H) (hn₂_sq : n₂ * n₂ ∈ H)
    (hn₁_conj : ∀ h ∈ H, n₁ * h * n₁⁻¹ ∈ H) (hn₂_conj : ∀ h ∈ H, n₂ * h * n₂⁻¹ ∈ H)
    {m : ℕ} (hm : 3 ≤ m) (hm_rel : (n₁ * n₂) ^ m ∈ H)
    {w : E} (hw : w ∈ Subgroup.closure ((H : Set E) ∪ {n₁, n₂})) :
    ∃ k < m, ∃ h ∈ H,
      w = alternatingLeft n₂ n₁ k * h ∨ w = n₁ * alternatingLeft n₂ n₁ k * h := by
  let N := Subgroup.closure ((H : Set E) ∪ {n₁, n₂})
  have hnormN : N ≤ Subgroup.normalizer (H : Set E) :=
    normalizer_of_closure_generators hn₁_sq hn₂_sq hn₁_conj hn₂_conj
  have : (H.subgroupOf N).Normal := normal_subgroupOf_normalizer hnormN
  let a₁ : N := ⟨n₁, Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩
  let a₂ : N := ⟨n₂, Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩
  let q₁ : N ⧸ H.subgroupOf N := QuotientGroup.mk a₁
  let q₂ : N ⧸ H.subgroupOf N := QuotientGroup.mk a₂
  have hq₁ : q₁⁻¹ = q₁ := by
    rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hn₁_sq
  have hq₂ : q₂⁻¹ = q₂ := by
    rw [inv_eq_iff_mul_eq_one, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hn₂_sq
  have hq₁_sq : q₁ * q₁ = 1 := by nth_rw 1 [← hq₁]; exact inv_mul_cancel q₁
  have hq₂_sq : q₂ * q₂ = 1 := by nth_rw 1 [← hq₂]; exact inv_mul_cancel q₂
  have hqm : (q₁ * q₂) ^ m = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hm_rel
  have hswap : alternatingLeft q₁ q₂ m = alternatingLeft q₂ q₁ m :=
    alternatingLeft_swap_eq_quot hq₁ hq₂ hqm
  let S : Set (N ⧸ H.subgroupOf N) :=
    {q | ∃ k < m, q = alternatingLeft q₂ q₁ k ∨ q = q₁ * alternatingLeft q₂ q₁ k}
  have hS1 : ∀ x ∈ S, q₁ * x ∈ S := by
    rintro x ⟨k, hk, rfl | rfl⟩
    · exact ⟨k, hk, Or.inr rfl⟩
    · exact ⟨k, hk, Or.inl (by rw [← mul_assoc, hq₁_sq, one_mul])⟩
  have hS2 : ∀ x ∈ S, q₂ * x ∈ S := by
    rintro x ⟨k, hk, rfl | rfl⟩
    · cases k with
      | zero => exact ⟨1, by omega, Or.inl (by simp)⟩
      | succ j =>
        cases j with
        | zero => exact ⟨0, by omega, Or.inl (by simp [hq₂_sq])⟩
        | succ i =>
          refine ⟨i, by omega, Or.inr ?_⟩
          rw [alternatingLeft_succ, alternatingLeft_succ, ← mul_assoc, hq₂_sq, one_mul]
    · have hprod : q₂ * (q₁ * alternatingLeft q₂ q₁ k) = alternatingLeft q₂ q₁ (k + 2) := by
        rw [alternatingLeft_succ, alternatingLeft_succ]
      rw [hprod]
      rcases lt_trichotomy (k + 2) m with hlt | heq | hgt
      · exact ⟨k + 2, hlt, Or.inl rfl⟩
      · have hm1 : m = (m - 1) + 1 := by omega
        refine ⟨m - 1, by omega, Or.inr ?_⟩
        rw [heq, ← hswap]
        nth_rw 1 [hm1]
        rw [alternatingLeft_succ]
      · have hk_eq : k = m - 1 := by omega
        have hm1 : m = (m - 1) + 1 := by omega
        have hm2 : m - 1 = (m - 2) + 1 := by omega
        refine ⟨m - 2, by omega, Or.inr ?_⟩
        rw [hk_eq, show m - 1 + 2 = m + 1 by omega, alternatingLeft_succ, hswap]
        nth_rw 1 [hm1]
        rw [alternatingLeft_succ, ← mul_assoc, hq₂_sq, one_mul]
        nth_rw 1 [hm2]
        rw [alternatingLeft_succ]
  let M : Subgroup (N ⧸ H.subgroupOf N) :=
    { carrier := {q | (∀ x ∈ S, q * x ∈ S) ∧ (∀ x ∈ S, q⁻¹ * x ∈ S)}
      mul_mem' := fun {a b} ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ ↦
        ⟨fun x hx ↦ by rw [mul_assoc]; exact ha₁ _ (hb₁ x hx),
         fun x hx ↦ by rw [_root_.mul_inv_rev, mul_assoc]; exact hb₂ _ (ha₂ x hx)⟩
      one_mem' := ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
      inv_mem' := fun {a} ⟨ha₁, ha₂⟩ ↦ ⟨ha₂, fun x hx ↦ by simpa using ha₁ x hx⟩ }
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro q hq
    clear hq
    obtain ⟨⟨n, hn⟩, rfl⟩ := QuotientGroup.mk_surjective q
    induction hn using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hxH | rfl | rfl
      · have h1 : (QuotientGroup.mk ⟨x, Subgroup.subset_closure (Or.inl hxH)⟩ :
            N ⧸ H.subgroupOf N) = 1 := by
          rw [QuotientGroup.eq_one_iff]
          exact hxH
        rw [h1]
        exact M.one_mem
      · exact ⟨hS1, fun x hx ↦ by rw [hq₁]; exact hS1 x hx⟩
      · exact ⟨hS2, fun x hx ↦ by rw [hq₂]; exact hS2 x hx⟩
    | one => exact M.one_mem
    | mul x y _ _ ihx ihy =>
      exact M.mul_mem ihx ihy
    | inv x _ ihx =>
      exact M.inv_mem ihx
  have hmemS : (QuotientGroup.mk ⟨w, hw⟩ : N ⧸ H.subgroupOf N) ∈ S := by
    have hqM : (QuotientGroup.mk ⟨w, hw⟩ : N ⧸ H.subgroupOf N) ∈ M := hM_top ▸ Subgroup.mem_top _
    simpa only [mul_one] using hqM.1 1 ⟨0, by omega, Or.inl (by simp)⟩
  let altN (a b : N) (k : ℕ) : N := alternatingLeft a b k
  have haltN (a b : N) (k : ℕ) : ((altN a b k : N) : E) = alternatingLeft (a : E) b k := by
    induction k generalizing a b with
    | zero => rfl
    | succ k ih => simp only [altN, alternatingLeft_succ, Subgroup.coe_mul, ih b a]
  have hmap (x y : N) (k : ℕ) :
      (QuotientGroup.mk (altN x y k) : N ⧸ H.subgroupOf N) =
        alternatingLeft (QuotientGroup.mk x) (QuotientGroup.mk y) k := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simp [altN, alternatingLeft_succ, QuotientGroup.mk_mul, ih y x]
  obtain ⟨k, hk, hdisj⟩ := hmemS
  rcases hdisj with hdisj | hdisj
  · rw [← hmap a₂ a₁ k, QuotientGroup.eq] at hdisj
    have hmem : (((altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ : N) : E) ∈ H := by
      change (altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ ∈ H.subgroupOf N
      simpa only [_root_.mul_inv_rev, inv_inv] using (H.subgroupOf N).inv_mem hdisj
    refine ⟨k, hk, (((altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ : N) : E), hmem, Or.inl ?_⟩
    change w = alternatingLeft n₂ n₁ k * ((altN a₂ a₁ k : E)⁻¹ * w)
    rw [haltN]
    exact (mul_inv_cancel_left (alternatingLeft n₂ n₁ k) w).symm
  · rw [← hmap a₂ a₁ k, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hdisj
    have hmem : (((a₁ * altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ : N) : E) ∈ H := by
      change (a₁ * altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ ∈ H.subgroupOf N
      simpa only [_root_.mul_inv_rev, inv_inv] using (H.subgroupOf N).inv_mem hdisj
    refine ⟨k, hk, (((a₁ * altN a₂ a₁ k)⁻¹ * ⟨w, hw⟩ : N) : E), hmem, Or.inr ?_⟩
    change w = n₁ * alternatingLeft n₂ n₁ k * ((n₁ * (altN a₂ a₁ k : E))⁻¹ * w)
    rw [haltN (a := a₂) (b := a₁) k]
    exact (mul_inv_cancel_left (n₁ * alternatingLeft n₂ n₁ k) w).symm

private lemma simple_ne_and_order_of_dihedral {W : Type*} [Group W] {σ₁ σ₂ : W}
    (h1 : σ₁ * σ₁ = 1) (h2 : σ₂ * σ₂ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hord : orderOf (σ₁ * σ₂) = m) :
    σ₁ ≠ 1 ∧ σ₂ ≠ 1 ∧ σ₁ ≠ σ₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [one_mul] at hord
    have hdvd : orderOf σ₂ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using h2)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · rintro rfl
    rw [mul_one] at hord
    have hdvd : orderOf σ₁ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [sq] using h1)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · rintro rfl
    rw [h1, orderOf_one] at hord
    omega

/-- Ambient subgroup `⟨H₀ ⊔ U₀, closure (H₀ ∪ {n₁, n₂})⟩ ≤ E` generated by the Borel subgroup
`H₀ ⊔ U₀` and the Weyl subgroup `closure (H₀ ∪ {n₁, n₂})`. -/
def rankTwoSplitSubgroup {E : Type*} [Group E]
    (H₀ U₀ : Subgroup E) (n₁ n₂ : E) : Subgroup E :=
  Subgroup.closure (((H₀ ⊔ U₀ : Subgroup E) : Set E) ∪
    (Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) : Set E))

/-- Definitional unfolding of `Configuration.rankTwoSplitSubgroup`. -/
lemma rankTwoSplitSubgroup_def {E : Type*} [Group E]
    (H₀ U₀ : Subgroup E) (n₁ n₂ : E) :
    rankTwoSplitSubgroup H₀ U₀ n₁ n₂ =
      Subgroup.closure (((H₀ ⊔ U₀ : Subgroup E) : Set E) ∪
        (Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) : Set E)) := (rfl)

private lemma borel_le_rankTwoSplitSubgroup {E : Type*} [Group E]
    (H₀ U₀ : Subgroup E) (n₁ n₂ : E) :
    H₀ ⊔ U₀ ≤ rankTwoSplitSubgroup H₀ U₀ n₁ n₂ :=
  fun _ hx ↦ Subgroup.subset_closure (Or.inl hx)

private lemma weylN_le_rankTwoSplitSubgroup {E : Type*} [Group E]
    (H₀ U₀ : Subgroup E) (n₁ n₂ : E) :
    Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) ≤ rankTwoSplitSubgroup H₀ U₀ n₁ n₂ :=
  fun _ hx ↦ Subgroup.subset_closure (Or.inr hx)

private lemma inf_borel_eq_torus {d : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {H₀ U₀ : Subgroup (GL (Fin d) K)} {n₁ n₂ : monomialGroup (Fin d) K}
    (hH₀ : H₀ ≤ diagonalTorus K d) (hU₀ : U₀ ≤ upperUnitriangularGroup (Fin d) K)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀) :
    (H₀ ⊔ U₀) ⊓ Subgroup.closure ((H₀ : Set (GL (Fin d) K)) ∪
        {(n₁ : GL (Fin d) K), (n₂ : GL (Fin d) K)}) = H₀ := by
  apply le_antisymm
  · rintro x ⟨hxB, hxN⟩
    have hN_le : Subgroup.closure ((H₀ : Set (GL (Fin d) K)) ∪
        {(n₁ : GL (Fin d) K), (n₂ : GL (Fin d) K)}) ≤ monomialGroup (Fin d) K := by
      rw [Subgroup.closure_le]
      intro y hy
      rcases hy with hyH | rfl | rfl
      · exact diagonalTorus_le_monomialGroup (hH₀ hyH)
      · exact n₁.2
      · exact n₂.2
    have hxM : x ∈ monomialGroup (Fin d) K := hN_le hxN
    have hxUp : x ∈ upperTriangularGroup (Fin d) K :=
      (sup_le (hH₀.trans UpperTriangularGroup.diagonalTorus_le)
        (hU₀.trans UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup)) hxB
    have hxT : x ∈ diagonalTorus K d := mem_diagonalTorus_of_mem_monomialGroup hxM hxUp
    obtain ⟨h, hh, u, hu, rfl⟩ := (mem_sup_iff_exists_mul_left hnormU).mp hxB
    have huT : u ∈ diagonalTorus K d := by
      have hmem := (diagonalTorus K d).mul_mem ((diagonalTorus K d).inv_mem (hH₀ hh)) hxT
      simpa only [inv_mul_cancel_left] using hmem
    obtain ⟨t, ht⟩ := mem_diagonalTorus_iff_exists_diagGL.mp huT
    have ht1 : t = 1 := funext fun i ↦ Units.ext <| by
      have hd : (u : Matrix (Fin d) (Fin d) K) i i = 1 :=
        UpperUnitriangularGroup.apply_diag ⟨u, hU₀ hu⟩ i
      rw [← ht, diagGL_coe, Matrix.diagonal_apply_eq] at hd
      exact hd
    have hu1 : u = 1 := by rw [← ht, ht1, map_one]
    simpa [hu1] using hh
  · intro h hh
    exact ⟨Subgroup.mem_sup_left hh, Subgroup.subset_closure (Or.inl hh)⟩

private lemma mul_doubleCoset_subset_step {E : Type*} [Group E] {m : ℕ} (hm : 3 ≤ m)
    {H₀ U₀ U U' : Subgroup E} {n n_other : E}
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hn_sq : n * n ∈ H₀) (hn_other_sq : n_other * n_other ∈ H₀)
    (hn_norm : ∀ h ∈ H₀, n * h * n⁻¹ ∈ H₀)
    (hn_other_norm : ∀ h ∈ H₀, n_other * h * n_other⁻¹ ∈ H₀)
    (hm_rel : (n * n_other) ^ m ∈ H₀)
    (_hU_le : U ≤ U₀) (_hU'_le : U' ≤ U₀)
    (hU_fac : (U' : Set E) * (U : Set E) = (U₀ : Set E))
    (hU'_conj : ∀ u ∈ U', n⁻¹ * u * n ∈ U₀)
    (hU_sq_conj : ∀ u ∈ U, (n * n)⁻¹ * u * (n * n) ∈ U)
    (hU_bruhat : ∀ u ∈ U, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U, n * u * n⁻¹ = b * n * v)
    (hU_pos : ∀ k < m, ∀ u ∈ U,
      (alternatingLeft n_other n k)⁻¹ * u * alternatingLeft n_other n k ∈ U₀)
    (w : E) (hw : w ∈ Subgroup.closure ((H₀ : Set E) ∪ {n, n_other})) :
    DoubleCoset.doubleCoset n ((H₀ ⊔ U₀ : Subgroup E) : Set E)
          ((H₀ ⊔ U₀ : Subgroup E) : Set E) *
        DoubleCoset.doubleCoset w ((H₀ ⊔ U₀ : Subgroup E) : Set E)
          ((H₀ ⊔ U₀ : Subgroup E) : Set E) ⊆
      DoubleCoset.doubleCoset (n * w) ((H₀ ⊔ U₀ : Subgroup E) : Set E)
          ((H₀ ⊔ U₀ : Subgroup E) : Set E) ∪
        DoubleCoset.doubleCoset w ((H₀ ⊔ U₀ : Subgroup E) : Set E)
          ((H₀ ⊔ U₀ : Subgroup E) : Set E) := by
  let B₀ : Subgroup E := H₀ ⊔ U₀
  intro x hx
  rcases Set.mem_mul.mp hx with ⟨y, hy, z, hz, rfl⟩
  rcases DoubleCoset.mem_doubleCoset.mp hy with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  rcases DoubleCoset.mem_doubleCoset.mp hz with ⟨b₃, hb₃, b₄, hb₄, rfl⟩
  obtain ⟨h, hh, u₀, hu₀, hmul⟩ := (mem_sup_iff_exists_mul_left hnormU).mp (B₀.mul_mem hb₂ hb₃)
  have hu₀_fac : u₀ ∈ (U' : Set E) * (U : Set E) := hU_fac.symm ▸ (SetLike.mem_coe.mpr hu₀)
  rcases Set.mem_mul.mp hu₀_fac with ⟨u', hu', u, hu, hu₀eq⟩
  have hnh : n * h * n⁻¹ ∈ H₀ := hn_norm h hh
  have hnu' : n * u' * n⁻¹ ∈ U₀ := by
    have hconj : n * u' * n⁻¹ = (n * n) * (n⁻¹ * u' * n) * (n * n)⁻¹ := by group
    rw [hconj]
    exact hnormU (n * n) hn_sq (n⁻¹ * u' * n) (hU'_conj u' hu')
  let b_L : E := b₁ * (n * h * n⁻¹) * (n * u' * n⁻¹)
  have hb_L : b_L ∈ B₀ :=
    B₀.mul_mem (B₀.mul_mem hb₁ (Subgroup.mem_sup_left hnh)) (Subgroup.mem_sup_right hnu')
  have hrew : (b₁ * n * b₂) * (b₃ * w * b₄) = b_L * n * u * w * b₄ := by
    have hmul' : b₂ * b₃ = h * u' * u := by rw [hmul, ← hu₀eq, mul_assoc]
    dsimp [b_L]
    calc (b₁ * n * b₂) * (b₃ * w * b₄)
        = b₁ * n * (b₂ * b₃) * w * b₄ := by group
      _ = b₁ * n * (h * u' * u) * w * b₄ := by rw [hmul']
      _ = (b₁ * (n * h * n⁻¹) * (n * u' * n⁻¹)) * n * u * w * b₄ := by group
  rw [hrew]
  have hpos_conj : ∀ (k : ℕ) (_ : k < m) (h_w : E) (_ : h_w ∈ H₀) (v : E) (_ : v ∈ U),
      (alternatingLeft n_other n k * h_w)⁻¹ * v * (alternatingLeft n_other n k * h_w) ∈ U₀ := by
    intro k hk h_w hh_w v hv
    have h1 := hU_pos k hk v hv
    have h2 := hnormU h_w⁻¹ (H₀.inv_mem hh_w)
      ((alternatingLeft n_other n k)⁻¹ * v * alternatingLeft n_other n k) h1
    simpa only [inv_inv, _root_.mul_inv_rev, mul_assoc] using h2
  obtain ⟨k, hk, h_w, hh_w, hw_eq | hw_eq⟩ :=
    alternatingLeft_cover_of_dihedral hn_sq hn_other_sq hn_norm hn_other_norm hm hm_rel hw
  · left
    have huw : w⁻¹ * u * w ∈ U₀ := hw_eq ▸ hpos_conj k hk h_w hh_w u hu
    refine DoubleCoset.mem_doubleCoset.mpr ⟨b_L, hb_L, w⁻¹ * u * w * b₄,
      B₀.mul_mem (Subgroup.mem_sup_right huw) hb₄, ?_⟩
    group
  · by_cases hu1 : u = 1
    · left
      refine DoubleCoset.mem_doubleCoset.mpr ⟨b_L, hb_L, b₄, hb₄, ?_⟩
      subst hu1
      group
    · right
      obtain ⟨b_u, hb_u, v, hv, hbru⟩ := hU_bruhat u hu hu1
      have hv' : (n * n)⁻¹ * v * (n * n) ∈ U := hU_sq_conj v hv
      have huR : (alternatingLeft n_other n k * h_w)⁻¹ * ((n * n)⁻¹ * v * (n * n)) *
          (alternatingLeft n_other n k * h_w) ∈ U₀ :=
        hpos_conj k hk h_w hh_w _ hv'
      refine DoubleCoset.mem_doubleCoset.mpr ⟨b_L * b_u * (n * n),
        B₀.mul_mem (B₀.mul_mem hb_L hb_u) (Subgroup.mem_sup_left hn_sq),
        (alternatingLeft n_other n k * h_w)⁻¹ * ((n * n)⁻¹ * v * (n * n)) *
          (alternatingLeft n_other n k * h_w) * b₄,
        B₀.mul_mem (Subgroup.mem_sup_right huR) hb₄, ?_⟩
      have hbru' : n * u = b_u * n * v * n := by
        calc n * u = (n * u * n⁻¹) * n := by group
          _ = (b_u * n * v) * n := by rw [hbru]
      rw [mul_assoc b_L n u, hbru', hw_eq]
      group

private lemma exists_conj_not_mem_of_bruhat {E : Type*} [Group E]
    {H₀ U₀ U N₀ : Subgroup E} {n : E}
    (hBN₀ : (H₀ ⊔ U₀) ⊓ N₀ = H₀)
    (hn_not_H₀ : n ∉ H₀) (hnN : n ∈ N₀)
    (hU_le : U ≤ U₀)
    (hU_bruhat : ∀ u ∈ U, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U, n * u * n⁻¹ = b * n * v)
    (hU_nontriv : 2 ≤ Nat.card U) :
    ∃ u ∈ H₀ ⊔ U₀, n * u * n⁻¹ ∉ H₀ ⊔ U₀ := by
  have : Finite U := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨u, hu⟩, hune⟩ := exists_ne (1 : U)
  have hu1 : u ≠ 1 := fun h ↦ hune (Subtype.ext h)
  refine ⟨u, Subgroup.mem_sup_right (hU_le hu), fun hmem ↦ hn_not_H₀ ?_⟩
  obtain ⟨b, hb, v, hv, hbru⟩ := hU_bruhat u hu hu1
  have hn_B₀ : n ∈ H₀ ⊔ U₀ := by
    have heq : n = b⁻¹ * (n * u * n⁻¹) * v⁻¹ := by rw [hbru]; group
    rw [heq]
    exact (H₀ ⊔ U₀).mul_mem ((H₀ ⊔ U₀).mul_mem ((H₀ ⊔ U₀).inv_mem hb) hmem)
      ((H₀ ⊔ U₀).inv_mem (Subgroup.mem_sup_right (hU_le hv)))
  exact hBN₀ ▸ ⟨hn_B₀, hnN⟩

private noncomputable def rankOneCosetEquiv {E : Type*} [Group E]
    {H₀ U₀ U U' G₀ : Subgroup E} {n : E}
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hB₀G : H₀ ⊔ U₀ ≤ G₀) (hnG : n ∈ G₀)
    (hBN_not : n ∉ H₀ ⊔ U₀)
    (hn_sq : n * n ∈ H₀) (hn_norm : ∀ h ∈ H₀, n * h * n⁻¹ ∈ H₀)
    (hU_le : U ≤ U₀) (_hU'_le : U' ≤ U₀)
    (hU_fac : (U' : Set E) * (U : Set E) = (U₀ : Set E))
    (hU'_conj : ∀ u ∈ U', n⁻¹ * u * n ∈ U₀)
    (hU_bruhat : ∀ u ∈ U, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U, n * u * n⁻¹ = b * n * v) :
    U ≃ ((H₀ ⊔ U₀).subgroupOf G₀ ⧸
      ((H₀ ⊔ U₀).subgroupOf G₀ ⊓
        (MulAut.conj (⟨n, hnG⟩ : G₀) • (H₀ ⊔ U₀).subgroupOf G₀)).subgroupOf
        ((H₀ ⊔ U₀).subgroupOf G₀)) := by
  let B₀ := H₀ ⊔ U₀
  let B := B₀.subgroupOf G₀
  let toB : U → B := fun u ↦ ⟨⟨u.1, hB₀G (Subgroup.mem_sup_right (hU_le u.2))⟩,
    Subgroup.mem_sup_right (hU_le u.2)⟩
  refine Equiv.ofBijective (fun u ↦ QuotientGroup.mk (toB u)) ⟨?_, ?_⟩
  · intro u₁ u₂ heq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_conj_smul_iff] at heq
    have hw_conj : n⁻¹ * (u₁.1⁻¹ * u₂.1) * n ∈ B₀ := heq.2
    have hwU : u₁.1⁻¹ * u₂.1 ∈ U := U.mul_mem (U.inv_mem u₁.2) u₂.2
    by_contra hne
    have hw1 : u₁.1⁻¹ * u₂.1 ≠ 1 := fun h ↦ hne (Subtype.ext (inv_mul_eq_one.mp h))
    obtain ⟨b, hb, v, hv, hbru⟩ := hU_bruhat _ hwU hw1
    have hconjB : n * (u₁.1⁻¹ * u₂.1) * n⁻¹ ∈ B₀ := by
      have heq' : n * (u₁.1⁻¹ * u₂.1) * n⁻¹ =
          (n * n) * (n⁻¹ * (u₁.1⁻¹ * u₂.1) * n) * (n * n)⁻¹ := by group
      rw [heq']
      exact B₀.mul_mem (B₀.mul_mem (Subgroup.mem_sup_left hn_sq) hw_conj)
        (B₀.inv_mem (Subgroup.mem_sup_left hn_sq))
    have hnB : n ∈ B₀ := by
      have heqn : n = b⁻¹ * (n * (u₁.1⁻¹ * u₂.1) * n⁻¹) * v⁻¹ := by rw [hbru]; group
      rw [heqn]
      exact B₀.mul_mem (B₀.mul_mem (B₀.inv_mem hb) hconjB)
        (B₀.inv_mem (Subgroup.mem_sup_right (hU_le hv)))
    exact hBN_not hnB
  · intro q
    obtain ⟨b₀, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u₀, hu₀, h, hh, hmul⟩ := (mem_sup_iff_exists_mul hnormU).mp b₀.2
    have hfac' : (U : Set E) * (U' : Set E) = (U₀ : Set E) := subgroup_mul_swap hU_fac
    have hu₀' : u₀ ∈ (U : Set E) * (U' : Set E) := hfac'.symm ▸ (SetLike.mem_coe.mpr hu₀)
    rcases Set.mem_mul.mp hu₀' with ⟨u, hu, u', hu', hu₀eq⟩
    refine ⟨⟨u, hu⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_conj_smul_iff]
    refine ⟨B.mul_mem (B.inv_mem (toB ⟨u, hu⟩).2) b₀.2, ?_⟩
    change n⁻¹ * (u⁻¹ * ((b₀ : G₀) : E)) * n ∈ B₀
    have hmul' : ((b₀ : G₀) : E) = u₀ * h := hmul
    have heq' : u⁻¹ * ((b₀ : G₀) : E) = u' * h := by
      calc u⁻¹ * ((b₀ : G₀) : E) = u⁻¹ * (u₀ * h) := by rw [hmul']
        _ = u⁻¹ * ((u * u') * h) := by rw [hu₀eq]
        _ = u' * h := by group
    rw [heq', (by group : n⁻¹ * (u' * h) * n = (n⁻¹ * u' * n) * (n⁻¹ * h * n))]
    exact B₀.mul_mem (Subgroup.mem_sup_right (hU'_conj u' hu'))
      (Subgroup.mem_sup_left (mem_normalizer_of_conj_inv hn_sq hn_norm hh))

/-- Construction of a **split rank-two Tits system** (`TauCeti.TitsSystem`) on
`Configuration.rankTwoSplitSubgroup H₀ U₀ n₁ n₂ ≤ E` inside any ambient group `E`. -/
noncomputable def rankTwoSplitTitsSystemOfBorel {E : Type*} [Group E] {m : ℕ} (hm : 3 ≤ m)
    (H₀ U₀ U₁ U₂ U₁' U₂' : Subgroup E) (n₁ n₂ : E)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hBN₀ : (H₀ ⊔ U₀) ⊓ Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) = H₀)
    (hn₁_sq : n₁ * n₁ ∈ H₀) (hn₂_sq : n₂ * n₂ ∈ H₀)
    (hn₁_norm : ∀ h ∈ H₀, n₁ * h * n₁⁻¹ ∈ H₀)
    (hn₂_norm : ∀ h ∈ H₀, n₂ * h * n₂⁻¹ ∈ H₀)
    (hm_rel : (n₁ * n₂) ^ m ∈ H₀)
    (hm_min : ∀ k, 0 < k → k < m → (n₁ * n₂) ^ k ∉ H₀)
    (hU₁_le : U₁ ≤ U₀) (hU₁'_le : U₁' ≤ U₀)
    (hU₁_fac : (U₁' : Set E) * (U₁ : Set E) = (U₀ : Set E))
    (hU₁'_conj : ∀ u ∈ U₁', n₁⁻¹ * u * n₁ ∈ U₀)
    (hU₁_sq_conj : ∀ u ∈ U₁, (n₁ * n₁)⁻¹ * u * (n₁ * n₁) ∈ U₁)
    (hU₁_bruhat : ∀ u ∈ U₁, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₁, n₁ * u * n₁⁻¹ = b * n₁ * v)
    (hU₁_pos : ∀ k < m, ∀ u ∈ U₁,
      (alternatingLeft n₂ n₁ k)⁻¹ * u * alternatingLeft n₂ n₁ k ∈ U₀)
    (hU₁_nontriv : 2 ≤ Nat.card U₁)
    (hU₂_le : U₂ ≤ U₀) (hU₂'_le : U₂' ≤ U₀)
    (hU₂_fac : (U₂' : Set E) * (U₂ : Set E) = (U₀ : Set E))
    (hU₂'_conj : ∀ u ∈ U₂', n₂⁻¹ * u * n₂ ∈ U₀)
    (hU₂_sq_conj : ∀ u ∈ U₂, (n₂ * n₂)⁻¹ * u * (n₂ * n₂) ∈ U₂)
    (hU₂_bruhat : ∀ u ∈ U₂, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₂, n₂ * u * n₂⁻¹ = b * n₂ * v)
    (hU₂_pos : ∀ k < m, ∀ u ∈ U₂,
      (alternatingLeft n₁ n₂ k)⁻¹ * u * alternatingLeft n₁ n₂ k ∈ U₀)
    (hU₂_nontriv : 2 ≤ Nat.card U₂) :
    TauCeti.TitsSystem ↥(rankTwoSplitSubgroup H₀ U₀ n₁ n₂) :=
  let B₀ := H₀ ⊔ U₀
  let N₀ := Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂})
  let G₀ := rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  let B : Subgroup G₀ := B₀.subgroupOf G₀
  let N : Subgroup G₀ := N₀.subgroupOf G₀
  have hB₀G : B₀ ≤ G₀ := borel_le_rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  have hN₀G : N₀ ≤ G₀ := weylN_le_rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  have hnormN₀ : N₀ ≤ Subgroup.normalizer (H₀ : Set E) :=
    normalizer_of_closure_generators hn₁_sq hn₂_sq hn₁_norm hn₂_norm
  have hmem_BN : ∀ x : N, x ∈ B.subgroupOf N ↔ ((x : G₀) : E) ∈ H₀ := fun x ↦
    ⟨fun hx ↦ hBN₀ ▸ ⟨hx, x.2⟩, fun hx ↦ Subgroup.mem_sup_left hx⟩
  have hnorm_BN : (B.subgroupOf N).Normal :=
    ⟨fun {x} hx y ↦ by
      rw [hmem_BN] at hx ⊢
      exact (Subgroup.mem_normalizer_iff.mp (hnormN₀ y.2) (x : E)).mp hx⟩
  let r₁ : N := ⟨⟨n₁, hN₀G (Subgroup.subset_closure (Or.inr (Or.inl rfl)))⟩,
    Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩
  let r₂ : N := ⟨⟨n₂, hN₀G (Subgroup.subset_closure (Or.inr (Or.inr rfl)))⟩,
    Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩
  let q₁ : N ⧸ B.subgroupOf N := QuotientGroup.mk r₁
  let q₂ : N ⧸ B.subgroupOf N := QuotientGroup.mk r₂
  have hq_ord : orderOf (q₁ * q₂) = m := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun k hkm hk0 ↦ ?_⟩
    · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmem_BN]
      exact hm_rel
    · rw [show (q₁ * q₂) ^ k = QuotientGroup.mk ((r₁ * r₂) ^ k) from by
          rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul],
        ne_eq, QuotientGroup.eq_one_iff, hmem_BN]
      exact hm_min k hk0 hkm
  have hne : q₁ ≠ 1 ∧ q₂ ≠ 1 ∧ q₁ ≠ q₂ := by
    have hq₁_sq : q₁ * q₁ = 1 := by
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, hmem_BN]; exact hn₁_sq
    have hq₂_sq : q₂ * q₂ = 1 := by
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, hmem_BN]; exact hn₂_sq
    exact simple_ne_and_order_of_dihedral hq₁_sq hq₂_sq hm hq_ord
  have hdc_iff : ∀ (r : G₀) (g : G₀),
      g ∈ DoubleCoset.doubleCoset r B B ↔
        (g : E) ∈ DoubleCoset.doubleCoset (r : E) (B₀ : Set E) (B₀ : Set E) := by
    intro r g
    constructor
    · intro h
      rcases DoubleCoset.mem_doubleCoset.mp h with ⟨b₁, hb₁, b₂, hb₂, hmul⟩
      exact DoubleCoset.mem_doubleCoset.mpr ⟨(b₁ : E), hb₁, (b₂ : E), hb₂,
        congrArg Subtype.val hmul⟩
    · intro h
      rcases DoubleCoset.mem_doubleCoset.mp h with ⟨b₁, hb₁, b₂, hb₂, hmul⟩
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨⟨b₁, hB₀G hb₁⟩, hb₁, ⟨b₂, hB₀G hb₂⟩, hb₂, Subtype.ext hmul⟩
  { subgroupB := B
    subgroupN := N
    closure_subgroupB_union_subgroupN := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ htop
      clear htop
      change (⟨x, hx⟩ : G₀) ∈ Subgroup.closure ((B : Set G₀) ∪ (N : Set G₀))
      induction hx using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hzB | hzN
        · exact Subgroup.subset_closure (Or.inl hzB)
        · exact Subgroup.subset_closure (Or.inr hzN)
      | one => exact Subgroup.one_mem _
      | mul z₁ z₂ _ _ ih₁ ih₂ =>
        exact Subgroup.mul_mem _ ih₁ ih₂
      | inv z _ ih =>
        exact Subgroup.inv_mem _ ih
    intersection_normal := hnorm_BN
    simple := {q₁, q₂}
    closure_simple := by
      have : (B.subgroupOf N).Normal := hnorm_BN
      rw [eq_top_iff]
      intro q htop
      clear htop
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
      suffices ∀ (z : E) (hz : z ∈ N₀),
          (QuotientGroup.mk (⟨⟨z, hN₀G hz⟩, hz⟩ : N) : N ⧸ B.subgroupOf N) ∈
            Subgroup.closure ({q₁, q₂} : Set (N ⧸ B.subgroupOf N)) by
        have hn_eq : (⟨⟨((n : G₀) : E), hN₀G n.2⟩, n.2⟩ : N) = n := Subtype.ext (Subtype.ext rfl)
        rw [← hn_eq]
        exact this _ n.2
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hzH | rfl | rfl
        · have h1 : (QuotientGroup.mk
              (⟨⟨z, hN₀G (Subgroup.subset_closure (Or.inl hzH))⟩,
                Subgroup.subset_closure (Or.inl hzH)⟩ : N) : N ⧸ B.subgroupOf N) = 1 := by
            rw [QuotientGroup.eq_one_iff]
            exact Subgroup.mem_sup_left hzH
          rw [h1]
          exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Or.inl rfl)
        · exact Subgroup.subset_closure (Or.inr rfl)
      | one =>
        exact Subgroup.one_mem _
      | mul z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
        have hmk : (QuotientGroup.mk
            (⟨⟨z₁ * z₂, hN₀G (N₀.mul_mem hz₁ hz₂)⟩, N₀.mul_mem hz₁ hz₂⟩ : N) :
              N ⧸ B.subgroupOf N) =
            QuotientGroup.mk (⟨⟨z₁, hN₀G hz₁⟩, hz₁⟩ : N) *
              QuotientGroup.mk (⟨⟨z₂, hN₀G hz₂⟩, hz₂⟩ : N) := by
          rw [← QuotientGroup.mk_mul]; rfl
        rw [hmk]
        exact Subgroup.mul_mem _ ih₁ ih₂
      | inv z hz ih =>
        have hmk : (QuotientGroup.mk
            (⟨⟨z⁻¹, hN₀G (N₀.inv_mem hz)⟩, N₀.inv_mem hz⟩ : N) :
              N ⧸ B.subgroupOf N) =
            (QuotientGroup.mk (⟨⟨z, hN₀G hz⟩, hz⟩ : N))⁻¹ := by
          rw [← QuotientGroup.mk_inv]; rfl
        rw [hmk]
        exact Subgroup.inv_mem _ ih
    exists_simpleRep_mul_self_mem := by
      rintro s (rfl | rfl)
      · exact ⟨r₁, rfl, (hmem_BN _).mpr hn₁_sq⟩
      · exact ⟨r₂, rfl, (hmem_BN _).mpr hn₂_sq⟩
    mul_doubleCoset_subset := by
      rintro s (rfl | rfl)
      · refine ⟨r₁, rfl, fun w x hx ↦ ?_⟩
        rcases Set.mem_mul.mp hx with ⟨y, hy, z, hz, rfl⟩
        have hstep := mul_doubleCoset_subset_step hm hnormU hn₁_sq hn₂_sq hn₁_norm hn₂_norm
          hm_rel hU₁_le hU₁'_le hU₁_fac hU₁'_conj hU₁_sq_conj hU₁_bruhat hU₁_pos (w : E) w.2
        have hsub : (y * z : E) ∈ DoubleCoset.doubleCoset n₁ (B₀ : Set E) (B₀ : Set E) *
            DoubleCoset.doubleCoset ((w : G₀) : E) (B₀ : Set E) (B₀ : Set E) :=
          Set.mul_mem_mul ((hdc_iff _ _).mp hy) ((hdc_iff _ _).mp hz)
        rcases hstep hsub with hl | hr
        · left; exact (hdc_iff _ _).mpr hl
        · right; exact (hdc_iff _ _).mpr hr
      · refine ⟨r₂, rfl, fun w x hx ↦ ?_⟩
        rcases Set.mem_mul.mp hx with ⟨y, hy, z, hz, rfl⟩
        have hm_swap := pow_swap_mem_of_pow_mem hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel
        have hw' : ((w : G₀) : E) ∈ Subgroup.closure ((H₀ : Set E) ∪ {n₂, n₁}) := by
          rw [Set.pair_comm n₂ n₁]; exact w.2
        have hstep := mul_doubleCoset_subset_step hm hnormU hn₂_sq hn₁_sq hn₂_norm hn₁_norm
          hm_swap hU₂_le hU₂'_le hU₂_fac hU₂'_conj hU₂_sq_conj hU₂_bruhat hU₂_pos (w : E) hw'
        have hsub : (y * z : E) ∈ DoubleCoset.doubleCoset n₂ (B₀ : Set E) (B₀ : Set E) *
            DoubleCoset.doubleCoset ((w : G₀) : E) (B₀ : Set E) (B₀ : Set E) :=
          Set.mul_mem_mul ((hdc_iff _ _).mp hy) ((hdc_iff _ _).mp hz)
        rcases hstep hsub with hl | hr
        · left; exact (hdc_iff _ _).mpr hl
        · right; exact (hdc_iff _ _).mpr hr
    exists_conj_not_mem := by
      rintro s (rfl | rfl)
      · have hn₁_not : n₁ ∉ H₀ := fun h ↦ by
          have hq1 : q₁ = 1 := by
            rw [QuotientGroup.eq_one_iff, hmem_BN]
            exact h
          exact hne.1 hq1
        obtain ⟨u, hu, hnot⟩ := exists_conj_not_mem_of_bruhat hBN₀ hn₁_not r₁.2 hU₁_le
          hU₁_bruhat hU₁_nontriv
        exact ⟨r₁, rfl, ⟨⟨u, hB₀G hu⟩, hu⟩, fun hmem ↦ hnot hmem⟩
      · have hn₂_not : n₂ ∉ H₀ := fun h ↦ by
          have hq2 : q₂ = 1 := by
            rw [QuotientGroup.eq_one_iff, hmem_BN]
            exact h
          exact hne.2.1 hq2
        obtain ⟨u, hu, hnot⟩ := exists_conj_not_mem_of_bruhat hBN₀ hn₂_not r₂.2 hU₂_le
          hU₂_bruhat hU₂_nontriv
        exact ⟨r₂, rfl, ⟨⟨u, hB₀G hu⟩, hu⟩, fun hmem ↦ hnot hmem⟩ }

/-- Simple-reflection pair, dihedral Coxeter order, and rank-one index parameters of
`Configuration.rankTwoSplitTitsSystemOfBorel`. -/
theorem rankTwoSplitTitsSystemOfBorel_exists_simple_pair {E : Type*} [Group E] {m : ℕ}
    (hm : 3 ≤ m)
    (H₀ U₀ U₁ U₂ U₁' U₂' : Subgroup E) (n₁ n₂ : E)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hBN₀ : (H₀ ⊔ U₀) ⊓ Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) = H₀)
    (hn₁_sq : n₁ * n₁ ∈ H₀) (hn₂_sq : n₂ * n₂ ∈ H₀)
    (hn₁_norm : ∀ h ∈ H₀, n₁ * h * n₁⁻¹ ∈ H₀)
    (hn₂_norm : ∀ h ∈ H₀, n₂ * h * n₂⁻¹ ∈ H₀)
    (hm_rel : (n₁ * n₂) ^ m ∈ H₀)
    (hm_min : ∀ k, 0 < k → k < m → (n₁ * n₂) ^ k ∉ H₀)
    (hU₁_le : U₁ ≤ U₀) (hU₁'_le : U₁' ≤ U₀)
    (hU₁_fac : (U₁' : Set E) * (U₁ : Set E) = (U₀ : Set E))
    (hU₁'_conj : ∀ u ∈ U₁', n₁⁻¹ * u * n₁ ∈ U₀)
    (hU₁_sq_conj : ∀ u ∈ U₁, (n₁ * n₁)⁻¹ * u * (n₁ * n₁) ∈ U₁)
    (hU₁_bruhat : ∀ u ∈ U₁, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₁, n₁ * u * n₁⁻¹ = b * n₁ * v)
    (hU₁_pos : ∀ k < m, ∀ u ∈ U₁,
      (alternatingLeft n₂ n₁ k)⁻¹ * u * alternatingLeft n₂ n₁ k ∈ U₀)
    (hU₁_nontriv : 2 ≤ Nat.card U₁)
    (hU₂_le : U₂ ≤ U₀) (hU₂'_le : U₂' ≤ U₀)
    (hU₂_fac : (U₂' : Set E) * (U₂ : Set E) = (U₀ : Set E))
    (hU₂'_conj : ∀ u ∈ U₂', n₂⁻¹ * u * n₂ ∈ U₀)
    (hU₂_sq_conj : ∀ u ∈ U₂, (n₂ * n₂)⁻¹ * u * (n₂ * n₂) ∈ U₂)
    (hU₂_bruhat : ∀ u ∈ U₂, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₂, n₂ * u * n₂⁻¹ = b * n₂ * v)
    (hU₂_pos : ∀ k < m, ∀ u ∈ U₂,
      (alternatingLeft n₁ n₂ k)⁻¹ * u * alternatingLeft n₁ n₂ k ∈ U₀)
    (hU₂_nontriv : 2 ≤ Nat.card U₂) :
    let T := rankTwoSplitTitsSystemOfBorel hm H₀ U₀ U₁ U₂ U₁' U₂' n₁ n₂ hnormU hBN₀
      hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel hm_min hU₁_le hU₁'_le hU₁_fac hU₁'_conj
      hU₁_sq_conj hU₁_bruhat hU₁_pos hU₁_nontriv hU₂_le hU₂'_le hU₂_fac hU₂'_conj
      hU₂_sq_conj hU₂_bruhat hU₂_pos hU₂_nontriv
    ∃ s₁ s₂ : T.simple, s₁ ≠ s₂ ∧ (∀ s : T.simple, s = s₁ ∨ s = s₂) ∧
      orderOf ((s₁ : T.WeylGroup) * s₂) = m ∧
      PaperLib.TitsSystem.rankOneParam T s₁ = Nat.card U₁ ∧
      PaperLib.TitsSystem.rankOneParam T s₂ = Nat.card U₂ := by
  intro T
  let G₀ := rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  let N₀ := Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂})
  have hB₀G : H₀ ⊔ U₀ ≤ G₀ := borel_le_rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  have hN₀G : N₀ ≤ G₀ := weylN_le_rankTwoSplitSubgroup H₀ U₀ n₁ n₂
  let r₁ : T.subgroupN := (⟨⟨n₁, hN₀G (Subgroup.subset_closure (Or.inr (Or.inl rfl)))⟩,
    Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩ : N₀.subgroupOf G₀)
  let r₂ : T.subgroupN := (⟨⟨n₂, hN₀G (Subgroup.subset_closure (Or.inr (Or.inr rfl)))⟩,
    Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩ : N₀.subgroupOf G₀)
  have hr₁ : (QuotientGroup.mk r₁ : T.WeylGroup) ∈ T.simple := Or.inl rfl
  have hr₂ : (QuotientGroup.mk r₂ : T.WeylGroup) ∈ T.simple := Or.inr rfl
  let s₁ : T.simple := ⟨QuotientGroup.mk r₁, hr₁⟩
  let s₂ : T.simple := ⟨QuotientGroup.mk r₂, hr₂⟩
  have hmem_BN : ∀ x : T.subgroupN, x ∈ T.subgroupB.subgroupOf T.subgroupN ↔ ((x : G₀) : E) ∈ H₀ :=
    fun x ↦ ⟨fun hx ↦ by
      have hmem : ((x : G₀) : E) ∈ (H₀ ⊔ U₀) ⊓ N₀ := ⟨hx, x.2⟩
      rwa [hBN₀] at hmem, fun hx ↦ Subgroup.mem_sup_left hx⟩
  have hord : orderOf ((s₁ : T.WeylGroup) * s₂) = m := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨?_, fun k hkm hk0 ↦ ?_⟩
    · change (QuotientGroup.mk r₁ * QuotientGroup.mk r₂ : T.WeylGroup) ^ m = 1
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hmem_BN]
      exact hm_rel
    · rw [show ((s₁ : T.WeylGroup) * (s₂ : T.WeylGroup)) ^ k =
            QuotientGroup.mk ((r₁ * r₂) ^ k) from by
          change (QuotientGroup.mk r₁ * QuotientGroup.mk r₂ : T.WeylGroup) ^ k = _
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow],
        ne_eq, QuotientGroup.eq_one_iff, hmem_BN]
      exact hm_min k hk0 hkm
  have hq₁_sq : (s₁ : T.WeylGroup) * s₁ = 1 := T.simple_mul_simple_self s₁.2
  have hq₂_sq : (s₂ : T.WeylGroup) * s₂ = 1 := T.simple_mul_simple_self s₂.2
  have hne := simple_ne_and_order_of_dihedral hq₁_sq hq₂_sq hm hord
  have hs₁_ne : s₁ ≠ s₂ := fun h ↦ hne.2.2 (congrArg Subtype.val h)
  have hcover : ∀ s : T.simple, s = s₁ ∨ s = s₂ := by
    rintro ⟨q, hq | hq⟩
    · left; exact Subtype.ext hq
    · right; exact Subtype.ext hq
  have hn₁_not_B₀ : n₁ ∉ H₀ ⊔ U₀ := fun h ↦ by
    have hq1 : (s₁ : T.WeylGroup) = 1 := by
      change (QuotientGroup.mk r₁ : T.WeylGroup) = 1
      rw [QuotientGroup.eq_one_iff, hmem_BN]
      have hmem : n₁ ∈ (H₀ ⊔ U₀) ⊓ N₀ := ⟨h, r₁.2⟩
      rwa [hBN₀] at hmem
    exact hne.1 hq1
  have hn₂_not_B₀ : n₂ ∉ H₀ ⊔ U₀ := fun h ↦ by
    have hq2 : (s₂ : T.WeylGroup) = 1 := by
      change (QuotientGroup.mk r₂ : T.WeylGroup) = 1
      rw [QuotientGroup.eq_one_iff, hmem_BN]
      have hmem : n₂ ∈ (H₀ ⊔ U₀) ⊓ N₀ := ⟨h, r₂.2⟩
      rwa [hBN₀] at hmem
    exact hne.2.1 hq2
  have hparam₁ : PaperLib.TitsSystem.rankOneParam T s₁ = Nat.card U₁ := by
    rw [PaperLib.TitsSystem.rankOneParam_eq_relIndex (T := T) (n := r₁) rfl]
    have e := rankOneCosetEquiv hnormU hB₀G r₁.1.2 hn₁_not_B₀ hn₁_sq hn₁_norm
      hU₁_le hU₁'_le hU₁_fac hU₁'_conj hU₁_bruhat
    exact (Nat.card_congr e).symm
  have hparam₂ : PaperLib.TitsSystem.rankOneParam T s₂ = Nat.card U₂ := by
    rw [PaperLib.TitsSystem.rankOneParam_eq_relIndex (T := T) (n := r₂) rfl]
    have e := rankOneCosetEquiv hnormU hB₀G r₂.1.2 hn₂_not_B₀ hn₂_sq hn₂_norm
      hU₂_le hU₂'_le hU₂_fac hU₂'_conj hU₂_bruhat
    exact (Nat.card_congr e).symm
  exact ⟨s₁, s₂, hs₁_ne, hcover, hord, hparam₁, hparam₂⟩

/-- Existence of a finite thick generalized `m`-gon of polygon order `(Nat.card U₂, Nat.card U₁)`
from a split rank-two Borel-Weyl configuration inside a finite group `E`. -/
theorem exists_isGeneralizedPolygon_of_rankTwoSplitOfBorel {E : Type u} [Group E] [Finite E]
    {m : ℕ} (hm : 3 ≤ m)
    (H₀ U₀ U₁ U₂ U₁' U₂' : Subgroup E) (n₁ n₂ : E)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hBN₀ : (H₀ ⊔ U₀) ⊓ Subgroup.closure ((H₀ : Set E) ∪ {n₁, n₂}) = H₀)
    (hn₁_sq : n₁ * n₁ ∈ H₀) (hn₂_sq : n₂ * n₂ ∈ H₀)
    (hn₁_norm : ∀ h ∈ H₀, n₁ * h * n₁⁻¹ ∈ H₀)
    (hn₂_norm : ∀ h ∈ H₀, n₂ * h * n₂⁻¹ ∈ H₀)
    (hm_rel : (n₁ * n₂) ^ m ∈ H₀)
    (hm_min : ∀ k, 0 < k → k < m → (n₁ * n₂) ^ k ∉ H₀)
    (hU₁_le : U₁ ≤ U₀) (hU₁'_le : U₁' ≤ U₀)
    (hU₁_fac : (U₁' : Set E) * (U₁ : Set E) = (U₀ : Set E))
    (hU₁'_conj : ∀ u ∈ U₁', n₁⁻¹ * u * n₁ ∈ U₀)
    (hU₁_sq_conj : ∀ u ∈ U₁, (n₁ * n₁)⁻¹ * u * (n₁ * n₁) ∈ U₁)
    (hU₁_bruhat : ∀ u ∈ U₁, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₁, n₁ * u * n₁⁻¹ = b * n₁ * v)
    (hU₁_pos : ∀ k < m, ∀ u ∈ U₁,
      (alternatingLeft n₂ n₁ k)⁻¹ * u * alternatingLeft n₂ n₁ k ∈ U₀)
    (hU₁_nontriv : 2 ≤ Nat.card U₁)
    (hU₂_le : U₂ ≤ U₀) (hU₂'_le : U₂' ≤ U₀)
    (hU₂_fac : (U₂' : Set E) * (U₂ : Set E) = (U₀ : Set E))
    (hU₂'_conj : ∀ u ∈ U₂', n₂⁻¹ * u * n₂ ∈ U₀)
    (hU₂_sq_conj : ∀ u ∈ U₂, (n₂ * n₂)⁻¹ * u * (n₂ * n₂) ∈ U₂)
    (hU₂_bruhat : ∀ u ∈ U₂, u ≠ 1 → ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₂, n₂ * u * n₂⁻¹ = b * n₂ * v)
    (hU₂_pos : ∀ k < m, ∀ u ∈ U₂,
      (alternatingLeft n₁ n₂ k)⁻¹ * u * alternatingLeft n₁ n₂ k ∈ U₀)
    (hU₂_nontriv : 2 ≤ Nat.card U₂) :
    ∃ (P L : Type u) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L m ∧ HasPolygonOrder P L (Nat.card U₂) (Nat.card U₁) := by
  let T := rankTwoSplitTitsSystemOfBorel hm H₀ U₀ U₁ U₂ U₁' U₂' n₁ n₂ hnormU hBN₀
    hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel hm_min hU₁_le hU₁'_le hU₁_fac hU₁'_conj
    hU₁_sq_conj hU₁_bruhat hU₁_pos hU₁_nontriv hU₂_le hU₂'_le hU₂_fac hU₂'_conj
    hU₂_sq_conj hU₂_bruhat hU₂_pos hU₂_nontriv
  obtain ⟨s₁, s₂, hne, hcover, hord, hq₁, hq₂⟩ :=
    rankTwoSplitTitsSystemOfBorel_exists_simple_pair hm H₀ U₀ U₁ U₂ U₁' U₂' n₁ n₂ hnormU hBN₀
      hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel hm_min hU₁_le hU₁'_le hU₁_fac hU₁'_conj
      hU₁_sq_conj hU₁_bruhat hU₁_pos hU₁_nontriv hU₂_le hU₂'_le hU₂_fac hU₂'_conj
      hU₂_sq_conj hU₂_bruhat hU₂_pos hU₂_nontriv
  have hpoly := RankTwoPoint.isGeneralizedPolygon T hne hcover (hord ▸ hm)
    (hq₁ ▸ hU₁_nontriv) (hq₂ ▸ hU₂_nontriv)
  rw [hord, hq₁, hq₂] at hpoly
  have : Finite (RankTwoPoint T s₁) :=
    Finite.of_injective RankTwoPoint.coset (fun _ _ h ↦ RankTwoPoint.ext h)
  have : Finite (RankTwoLine T s₁ s₂) :=
    Finite.of_injective RankTwoLine.coset (fun _ _ h ↦ RankTwoLine.ext h)
  exact ⟨RankTwoPoint T s₁, RankTwoLine T s₁ s₂, Fintype.ofFinite _, Fintype.ofFinite _,
    instMembershipRankTwoPointRankTwoLine, hpoly.1, hpoly.2⟩

private lemma pow_not_mem_of_monomialPerm_order {d m : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    {H₀ : Subgroup (GL (Fin d) K)} (hH₀ : H₀ ≤ diagonalTorus K d)
    {n₁ n₂ : monomialGroup (Fin d) K} (hord : orderOf (monomialPerm n₁ * monomialPerm n₂) = m)
    {k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    ((n₁ : GL (Fin d) K) * n₂) ^ k ∉ H₀ := by
  intro hmem
  have hpow : (((n₁ * n₂) ^ k : monomialGroup (Fin d) K) : GL (Fin d) K) =
      ((n₁ : GL (Fin d) K) * n₂) ^ k := by simp
  have hT : (((n₁ * n₂) ^ k : monomialGroup (Fin d) K) : GL (Fin d) K) ∈ diagonalTorus K d := by
    rw [hpow]
    exact hH₀ hmem
  have hperm1 : monomialPerm ((n₁ * n₂) ^ k) = 1 :=
    (mem_diagonalTorus_iff_monomialPerm_eq_one _).mp hT
  rw [map_pow, map_mul] at hperm1
  have hdvd : m ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hperm1
  have hle : m ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

/-- Construction of a **split rank-two Tits system** (`TauCeti.TitsSystem`) on
`Configuration.rankTwoSplitSubgroup H₀ U₀ n₁ n₂ ≤ GL (Fin d) K` from monomial generators
`n₁, n₂`, diagonal torus `H₀`, and upper-unitriangular `U₀`, valid over all nontrivial
commutative rings including `𝔽₂`. -/
noncomputable def rankTwoSplitTitsSystem {d m : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (hm : 3 ≤ m)
    (H₀ U₀ U₁ U₂ U₁' U₂' : Subgroup (GL (Fin d) K))
    (n₁ n₂ : monomialGroup (Fin d) K)
    (hH₀ : H₀ ≤ diagonalTorus K d)
    (hU₀ : U₀ ≤ upperUnitriangularGroup (Fin d) K)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hn₁_sq : (n₁ : GL (Fin d) K) * n₁ ∈ H₀)
    (hn₂_sq : (n₂ : GL (Fin d) K) * n₂ ∈ H₀)
    (hn₁_norm : ∀ h ∈ H₀, (n₁ : GL (Fin d) K) * h * (n₁ : GL (Fin d) K)⁻¹ ∈ H₀)
    (hn₂_norm : ∀ h ∈ H₀, (n₂ : GL (Fin d) K) * h * (n₂ : GL (Fin d) K)⁻¹ ∈ H₀)
    (hm_rel : ((n₁ : GL (Fin d) K) * n₂) ^ m ∈ H₀)
    (hord : orderOf (monomialPerm n₁ * monomialPerm n₂) = m)
    (hU₁_le : U₁ ≤ U₀) (hU₁'_le : U₁' ≤ U₀)
    (hU₁_fac : (U₁' : Set (GL (Fin d) K)) * (U₁ : Set (GL (Fin d) K)) = (U₀ : Set (GL (Fin d) K)))
    (hU₁'_conj : ∀ u ∈ U₁', (n₁ : GL (Fin d) K)⁻¹ * u * n₁ ∈ U₀)
    (hU₁_sq_conj : ∀ u ∈ U₁,
      ((n₁ : GL (Fin d) K) * n₁)⁻¹ * u * ((n₁ : GL (Fin d) K) * n₁) ∈ U₁)
    (hU₁_bruhat : ∀ u ∈ U₁, u ≠ 1 →
      ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₁, (n₁ : GL (Fin d) K) * u * (n₁ : GL (Fin d) K)⁻¹ = b * n₁ * v)
    (hU₁_pos : ∀ k < m, ∀ u ∈ U₁,
      (alternatingLeft (n₂ : GL (Fin d) K) n₁ k)⁻¹ * u * alternatingLeft (n₂ : GL (Fin d) K) n₁ k ∈
        U₀)
    (hU₁_nontriv : 2 ≤ Nat.card U₁)
    (hU₂_le : U₂ ≤ U₀) (hU₂'_le : U₂' ≤ U₀)
    (hU₂_fac : (U₂' : Set (GL (Fin d) K)) * (U₂ : Set (GL (Fin d) K)) = (U₀ : Set (GL (Fin d) K)))
    (hU₂'_conj : ∀ u ∈ U₂', (n₂ : GL (Fin d) K)⁻¹ * u * n₂ ∈ U₀)
    (hU₂_sq_conj : ∀ u ∈ U₂,
      ((n₂ : GL (Fin d) K) * n₂)⁻¹ * u * ((n₂ : GL (Fin d) K) * n₂) ∈ U₂)
    (hU₂_bruhat : ∀ u ∈ U₂, u ≠ 1 →
      ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₂, (n₂ : GL (Fin d) K) * u * (n₂ : GL (Fin d) K)⁻¹ = b * n₂ * v)
    (hU₂_pos : ∀ k < m, ∀ u ∈ U₂,
      (alternatingLeft (n₁ : GL (Fin d) K) n₂ k)⁻¹ * u * alternatingLeft (n₁ : GL (Fin d) K) n₂ k ∈
        U₀)
    (hU₂_nontriv : 2 ≤ Nat.card U₂) :
    TauCeti.TitsSystem ↥(rankTwoSplitSubgroup H₀ U₀ (n₁ : GL (Fin d) K) (n₂ : GL (Fin d) K)) :=
  rankTwoSplitTitsSystemOfBorel hm H₀ U₀ U₁ U₂ U₁' U₂' (n₁ : GL (Fin d) K) (n₂ : GL (Fin d) K)
    hnormU (inf_borel_eq_torus hH₀ hU₀ hnormU) hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel
    (fun _ hk0 hkm ↦ pow_not_mem_of_monomialPerm_order hH₀ hord hk0 hkm)
    hU₁_le hU₁'_le hU₁_fac hU₁'_conj hU₁_sq_conj hU₁_bruhat hU₁_pos hU₁_nontriv
    hU₂_le hU₂'_le hU₂_fac hU₂'_conj hU₂_sq_conj hU₂_bruhat hU₂_pos hU₂_nontriv

/-- Existence of a finite thick generalized `m`-gon of polygon order `(Nat.card U₂, Nat.card U₁)`
from a split rank-two monomial configuration inside `GL (Fin d) K` over a finite nontrivial
commutative ring `K`. -/
theorem exists_isGeneralizedPolygon_of_rankTwoSplit {d m : ℕ} {K : Type u} [CommRing K] [Finite K]
    [Nontrivial K] (hm : 3 ≤ m)
    (H₀ U₀ U₁ U₂ U₁' U₂' : Subgroup (GL (Fin d) K))
    (n₁ n₂ : monomialGroup (Fin d) K)
    (hH₀ : H₀ ≤ diagonalTorus K d)
    (hU₀ : U₀ ≤ upperUnitriangularGroup (Fin d) K)
    (hnormU : ∀ h ∈ H₀, ∀ u ∈ U₀, h * u * h⁻¹ ∈ U₀)
    (hn₁_sq : (n₁ : GL (Fin d) K) * n₁ ∈ H₀)
    (hn₂_sq : (n₂ : GL (Fin d) K) * n₂ ∈ H₀)
    (hn₁_norm : ∀ h ∈ H₀, (n₁ : GL (Fin d) K) * h * (n₁ : GL (Fin d) K)⁻¹ ∈ H₀)
    (hn₂_norm : ∀ h ∈ H₀, (n₂ : GL (Fin d) K) * h * (n₂ : GL (Fin d) K)⁻¹ ∈ H₀)
    (hm_rel : ((n₁ : GL (Fin d) K) * n₂) ^ m ∈ H₀)
    (hord : orderOf (monomialPerm n₁ * monomialPerm n₂) = m)
    (hU₁_le : U₁ ≤ U₀) (hU₁'_le : U₁' ≤ U₀)
    (hU₁_fac : (U₁' : Set (GL (Fin d) K)) * (U₁ : Set (GL (Fin d) K)) = (U₀ : Set (GL (Fin d) K)))
    (hU₁'_conj : ∀ u ∈ U₁', (n₁ : GL (Fin d) K)⁻¹ * u * n₁ ∈ U₀)
    (hU₁_sq_conj : ∀ u ∈ U₁,
      ((n₁ : GL (Fin d) K) * n₁)⁻¹ * u * ((n₁ : GL (Fin d) K) * n₁) ∈ U₁)
    (hU₁_bruhat : ∀ u ∈ U₁, u ≠ 1 →
      ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₁, (n₁ : GL (Fin d) K) * u * (n₁ : GL (Fin d) K)⁻¹ = b * n₁ * v)
    (hU₁_pos : ∀ k < m, ∀ u ∈ U₁,
      (alternatingLeft (n₂ : GL (Fin d) K) n₁ k)⁻¹ * u * alternatingLeft (n₂ : GL (Fin d) K) n₁ k ∈
        U₀)
    (hU₁_nontriv : 2 ≤ Nat.card U₁)
    (hU₂_le : U₂ ≤ U₀) (hU₂'_le : U₂' ≤ U₀)
    (hU₂_fac : (U₂' : Set (GL (Fin d) K)) * (U₂ : Set (GL (Fin d) K)) = (U₀ : Set (GL (Fin d) K)))
    (hU₂'_conj : ∀ u ∈ U₂', (n₂ : GL (Fin d) K)⁻¹ * u * n₂ ∈ U₀)
    (hU₂_sq_conj : ∀ u ∈ U₂,
      ((n₂ : GL (Fin d) K) * n₂)⁻¹ * u * ((n₂ : GL (Fin d) K) * n₂) ∈ U₂)
    (hU₂_bruhat : ∀ u ∈ U₂, u ≠ 1 →
      ∃ b ∈ H₀ ⊔ U₀, ∃ v ∈ U₂, (n₂ : GL (Fin d) K) * u * (n₂ : GL (Fin d) K)⁻¹ = b * n₂ * v)
    (hU₂_pos : ∀ k < m, ∀ u ∈ U₂,
      (alternatingLeft (n₁ : GL (Fin d) K) n₂ k)⁻¹ * u * alternatingLeft (n₁ : GL (Fin d) K) n₂ k ∈
        U₀)
    (hU₂_nontriv : 2 ≤ Nat.card U₂) :
    ∃ (P L : Type u) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L m ∧ HasPolygonOrder P L (Nat.card U₂) (Nat.card U₁) :=
  exists_isGeneralizedPolygon_of_rankTwoSplitOfBorel hm H₀ U₀ U₁ U₂ U₁' U₂'
    (n₁ : GL (Fin d) K) (n₂ : GL (Fin d) K) hnormU (inf_borel_eq_torus hH₀ hU₀ hnormU)
    hn₁_sq hn₂_sq hn₁_norm hn₂_norm hm_rel
    (fun _ hk0 hkm ↦ pow_not_mem_of_monomialPerm_order hH₀ hord hk0 hkm)
    hU₁_le hU₁'_le hU₁_fac hU₁'_conj hU₁_sq_conj hU₁_bruhat hU₁_pos hU₁_nontriv
    hU₂_le hU₂'_le hU₂_fac hU₂'_conj hU₂_sq_conj hU₂_bruhat hU₂_pos hU₂_nontriv

end SplitBNPairConstruction

end Configuration
end
