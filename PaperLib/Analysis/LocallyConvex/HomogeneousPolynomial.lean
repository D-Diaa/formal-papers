module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Homogeneous Polynomials, Symmetrization, and the Polarization Identity

This module develops the algebraic and topological foundations of $n$-homogeneous polynomials
between modules and topological vector spaces over characteristic-zero fields:

* Diagonal evaluation `LocallyConvex.evalDiag` of an $n$-multilinear map $L : V^n \to W$,
  producing the $n$-homogeneous map $x \mapsto L(x, \dots, x)$.
* Permutation invariance `LocallyConvex.IsSymmetricMultilinear` and explicit symmetrization
  `LocallyConvex.symmetrizeMultilinear` averaging over the symmetric group $S_n$.
* Rademacher sign polarization `LocallyConvex.polarize` and the **Polarization Identity**
  `LocallyConvex.polarize_evalDiag` reconstructing `symmetrizeMultilinear L` from `evalDiag L`.
* Uniqueness `LocallyConvex.IsHomogeneousPoly.existsUnique_isSymmetricMultilinear` of the
  symmetric $n$-multilinear map $\widecheck{P}$ (`LocallyConvex.IsHomogeneousPoly.inducingSymm`)
  inducing an $n$-homogeneous polynomial $P : V \to W$.
* Binomial Taylor expansion `LocallyConvex.IsHomogeneousPoly.apply_add_eq_sum_choose` and
  difference expansion for $n$-homogeneous polynomials, submodule structure
  `LocallyConvex.homogeneousPolySubmodule`, multiplicative grading over commutative algebras, and
  continuous $n$-homogeneous polynomials `LocallyConvex.IsContinuousHomogeneousPoly`.
-/

public section

noncomputable section

namespace LocallyConvex

/-! ### 1. Diagonal evaluation and permutation symmetry of multilinear maps -/

section AlgebraicBase

variable {𝕜 V W : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
  [AddCommMonoid W] [Module 𝕜 W] {n : ℕ}

/-- Diagonal evaluation $x \mapsto L(x, \dots, x)$ of an $n$-multilinear map $L : V^n \to W$. -/
@[expose]
def evalDiag (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) (x : V) : W :=
  L (fun _ ↦ x)

/-- Definitional unfolding of `evalDiag`. -/
theorem evalDiag_def (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) (x : V) :
    evalDiag L x = L (fun _ ↦ x) := by
  rfl

@[simp]
theorem evalDiag_zero_map (x : V) :
    evalDiag (0 : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) x = 0 := by
  rfl

@[simp]
theorem evalDiag_add_map (L₁ L₂ : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) (x : V) :
    evalDiag (L₁ + L₂) x = evalDiag L₁ x + evalDiag L₂ x := by
  rfl

@[simp]
theorem evalDiag_smul_map (c : 𝕜) (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W)
    (x : V) :
    evalDiag (c • L) x = c • evalDiag L x := by
  rfl

/-- Diagonal evaluation of an $n$-multilinear map is $n$-homogeneous:
`evalDiag L (c • x) = c ^ n • evalDiag L x`. -/
theorem evalDiag_smul (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) (c : 𝕜) (x : V) :
    evalDiag L (c • x) = c ^ n • evalDiag L x := by
  have h := L.map_smul_univ (fun _ : Fin n ↦ c) (fun _ : Fin n ↦ x)
  simpa [evalDiag] using h

/-- For $n > 0$, any multilinear diagonal evaluation vanishes at $0$. -/
theorem evalDiag_zero_of_pos (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W)
    (hn : 0 < n) :
    evalDiag L 0 = 0 :=
  L.map_coord_zero (⟨0, hn⟩ : Fin n) rfl

/-- Permuting variables preserves diagonal evaluation. -/
@[simp]
theorem evalDiag_domDomCongr (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W)
    (σ : Equiv.Perm (Fin n)) :
    evalDiag (L.domDomCongr σ) = evalDiag L := by
  ext x
  rfl

/-- An $n$-multilinear map $L : V^n \to W$ is symmetric if it is invariant under all coordinate
permutations in $S_n$. -/
@[expose]
def IsSymmetricMultilinear (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), L.domDomCongr σ = L

theorem isSymmetricMultilinear_def (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    IsSymmetricMultilinear L = ∀ σ : Equiv.Perm (Fin n), L.domDomCongr σ = L := by
  rfl

theorem isSymmetricMultilinear_iff {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} :
    IsSymmetricMultilinear L ↔
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), L (fun i ↦ v (σ i)) = L v := by
  simp [IsSymmetricMultilinear, MultilinearMap.ext_iff]

theorem IsSymmetricMultilinear.apply_comp_perm
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    L (fun i ↦ v (σ i)) = L v :=
  isSymmetricMultilinear_iff.mp hL σ v

theorem IsSymmetricMultilinear.apply_comp_equiv
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L)
    {f : Fin n → Fin n} (hf : Function.Bijective f) (v : Fin n → V) :
    L (fun i ↦ v (f i)) = L v :=
  hL.apply_comp_perm (Equiv.ofBijective f hf) v

theorem IsSymmetricMultilinear.zero :
    IsSymmetricMultilinear (0 : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) := by
  intro σ
  ext v
  rfl

theorem IsSymmetricMultilinear.add
    {L₁ L₂ : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W}
    (h₁ : IsSymmetricMultilinear L₁) (h₂ : IsSymmetricMultilinear L₂) :
    IsSymmetricMultilinear (L₁ + L₂) := by
  rw [isSymmetricMultilinear_iff] at h₁ h₂ ⊢
  intro σ v
  simp [h₁ σ v, h₂ σ v]

theorem IsSymmetricMultilinear.smul (c : 𝕜)
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L) :
    IsSymmetricMultilinear (c • L) := by
  rw [isSymmetricMultilinear_iff] at hL ⊢
  intro σ v
  simp [hL σ v]

end AlgebraicBase

/-- A map $P : V \to W$ is an $n$-homogeneous polynomial over $\mathbb{K}$ if it is induced via
diagonal evaluation by some $n$-multilinear map $L : V^n \to W$. -/
@[expose]
def IsHomogeneousPoly (𝕜 : Type*) {V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]
    (n : ℕ) (P : V → W) : Prop :=
  ∃ L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W, evalDiag L = P

theorem isHomogeneousPoly_def (𝕜 : Type*) {V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]
    (n : ℕ) (P : V → W) :
    IsHomogeneousPoly 𝕜 n P =
      ∃ L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W, evalDiag L = P := by
  rfl

section HomogeneousPolyBasic

variable {𝕜 V W : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
  [AddCommMonoid W] [Module 𝕜 W] {n : ℕ}

theorem isHomogeneousPoly_iff {P : V → W} :
    IsHomogeneousPoly 𝕜 n P ↔
      ∃ L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W, evalDiag L = P :=
  Iff.rfl

theorem isHomogeneousPoly_evalDiag (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    IsHomogeneousPoly 𝕜 n (evalDiag L) :=
  ⟨L, rfl⟩

theorem IsHomogeneousPoly.zero : IsHomogeneousPoly 𝕜 n (0 : V → W) :=
  ⟨0, rfl⟩

theorem IsHomogeneousPoly.add {P Q : V → W}
    (hP : IsHomogeneousPoly 𝕜 n P) (hQ : IsHomogeneousPoly 𝕜 n Q) :
    IsHomogeneousPoly 𝕜 n (P + Q) := by
  rcases hP with ⟨L₁, rfl⟩
  rcases hQ with ⟨L₂, rfl⟩
  exact ⟨L₁ + L₂, rfl⟩

theorem IsHomogeneousPoly.smul (c : 𝕜) {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) :
    IsHomogeneousPoly 𝕜 n (c • P) := by
  rcases hP with ⟨L, rfl⟩
  exact ⟨c • L, rfl⟩

theorem IsHomogeneousPoly.map_smul {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) (c : 𝕜) (x : V) :
    P (c • x) = c ^ n • P x := by
  rcases hP with ⟨L, rfl⟩
  exact evalDiag_smul L c x

theorem IsHomogeneousPoly.map_zero_of_pos {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P)
    (hn : 0 < n) : P 0 = 0 := by
  rcases hP with ⟨L, rfl⟩
  exact evalDiag_zero_of_pos L hn

end HomogeneousPolyBasic

/-- The $\mathbb{K}$-submodule of $n$-homogeneous polynomials $V \to W$. -/
@[expose]
def homogeneousPolySubmodule (𝕜 V W : Type*) [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W] (n : ℕ) :
    Submodule 𝕜 (V → W) where
  carrier := {P : V → W | IsHomogeneousPoly 𝕜 n P}
  zero_mem' := IsHomogeneousPoly.zero
  add_mem' hP hQ := hP.add hQ
  smul_mem' c _ hP := hP.smul c

@[simp]
theorem mem_homogeneousPolySubmodule_iff {𝕜 V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W] {n : ℕ} {P : V → W} :
    P ∈ homogeneousPolySubmodule 𝕜 V W n ↔ IsHomogeneousPoly 𝕜 n P :=
  Iff.rfl

/-! ### 2. Block tuples, symmetrization, and the Polarization Identity -/

/-- Block tuple $(x, \dots, x, y, \dots, y) \in V^n$ with $k$ initial copies of $x$ and $n - k$
remaining copies of $y$. -/
def splitBlockTuple {V : Type*} (n k : ℕ) (x y : V) : Fin n → V :=
  fun i ↦ if (i : ℕ) < k then x else y

theorem splitBlockTuple_apply {V : Type*} (n k : ℕ) (x y : V) (i : Fin n) :
    splitBlockTuple n k x y i = if (i : ℕ) < k then x else y := by
  rfl

@[simp]
theorem splitBlockTuple_zero {V : Type*} (n : ℕ) (x y : V) :
    splitBlockTuple n 0 x y = fun _ ↦ y := by
  ext i
  simp [splitBlockTuple]

@[simp]
theorem splitBlockTuple_self {V : Type*} (n : ℕ) (x y : V) :
    splitBlockTuple n n x y = fun _ ↦ x := by
  ext i
  simp [splitBlockTuple, i.isLt]

section BlockTuple

variable {𝕜 V W : Type*} [CommSemiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
  [AddCommMonoid W] [Module 𝕜 W] {n : ℕ}

/-- Any two binary choice tuples $s : \mathrm{Fin}\,n \to \mathrm{Bool}$ with $k$ `true` entries
give the same value under a symmetric $n$-multilinear map as `splitBlockTuple n k x y`. -/
theorem IsSymmetricMultilinear.apply_ite_eq_splitBlockTuple
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L)
    (s : Fin n → Bool) (x y : V) :
    L (fun i ↦ if s i then x else y) =
      L (splitBlockTuple n (Finset.univ.filter (fun i : Fin n ↦ s i = true)).card x y) := by
  classical
  let pA : Fin n → Prop := fun i ↦ s i = true
  set k := (Finset.univ.filter pA).card
  let pB : Fin n → Prop := fun i ↦ (i : ℕ) < k
  have hk_le : k ≤ n := by
    simpa [k] using Finset.card_le_univ (Finset.univ.filter pA)
  have hcardB : Fintype.card {i : Fin n // pB i} = k := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter pB).card = (Finset.range k).card := by
      refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, lt_of_lt_of_le hm hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    simpa using hbij
  have hcardA : Fintype.card {i : Fin n // pA i} = k := Fintype.card_subtype pA
  have hBA : Fintype.card {i : Fin n // pB i} = Fintype.card {i : Fin n // pA i} :=
    hcardB.trans hcardA.symm
  have hBcAc : Fintype.card {i : Fin n // ¬ pB i} = Fintype.card {i : Fin n // ¬ pA i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hBA]
  let e₁ : {i : Fin n // pB i} ≃ {i : Fin n // pA i} := Fintype.equivOfCardEq hBA
  let e₂ : {i : Fin n // ¬ pB i} ≃ {i : Fin n // ¬ pA i} := Fintype.equivOfCardEq hBcAc
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl pB).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl pA))
  have hfun : (fun i : Fin n ↦ (if s (σ i) then x else y)) = splitBlockTuple n k x y := by
    ext i
    by_cases hi : pB i
    · have hval : σ i = (e₁ ⟨i, hi⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      have hs : s (σ i) = true := by
        rw [hval]
        exact (e₁ ⟨i, hi⟩).2
      have hlt : (i : ℕ) < k := hi
      simp [splitBlockTuple, hlt, hs]
    · have hval : σ i = (e₂ ⟨i, hi⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      have hs_not : ¬ s (σ i) = true := by
        rw [hval]
        exact (e₂ ⟨i, hi⟩).2
      have hs : s (σ i) = false := Bool.eq_false_iff.mpr hs_not
      have hlt : ¬ (i : ℕ) < k := hi
      simp [splitBlockTuple, hlt, hs]
  rw [← hL.apply_comp_perm σ (fun i ↦ if s i then x else y)]
  exact congr_arg L hfun

end BlockTuple

/-- The $\pm 1$ Rademacher sign attached to a boolean value in a ring $\mathbb{K}$. -/
def pmSign (𝕜 : Type*) [Ring 𝕜] (b : Bool) : 𝕜 :=
  if b then 1 else -1

@[simp]
theorem pmSign_true (𝕜 : Type*) [Ring 𝕜] : pmSign 𝕜 true = 1 := by
  rfl

@[simp]
theorem pmSign_false (𝕜 : Type*) [Ring 𝕜] : pmSign 𝕜 false = -1 := by
  rfl

@[simp]
theorem pmSign_not (𝕜 : Type*) [Ring 𝕜] (b : Bool) :
    pmSign 𝕜 (!b) = -pmSign 𝕜 b := by
  cases b <;> simp [pmSign]

@[simp]
theorem pmSign_mul_self (𝕜 : Type*) [Ring 𝕜] (b : Bool) :
    pmSign 𝕜 b * pmSign 𝕜 b = 1 := by
  cases b <;> simp [pmSign]

section Polarization

variable {𝕜 V W : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] {n : ℕ}

/-- The symmetrization $L_s(v_1, \dots, v_n) = \frac{1}{n!} \sum_{\sigma \in S_n} L(v \circ \sigma)$
of an $n$-multilinear map $L : V^n \to W$. -/
@[expose]
def symmetrizeMultilinear (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W :=
  ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), L.domDomCongr σ

theorem symmetrizeMultilinear_def (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    symmetrizeMultilinear L =
      ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), L.domDomCongr σ := by
  rfl

@[simp]
theorem symmetrizeMultilinear_apply (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W)
    (v : Fin n → V) :
    symmetrizeMultilinear L v =
      ((n.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin n), L (fun i ↦ v (σ i)) := by
  simp [symmetrizeMultilinear]

/-- Symmetrization produces a permutation-symmetric multilinear map. -/
theorem isSymmetricMultilinear_symmetrize
    (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    IsSymmetricMultilinear (symmetrizeMultilinear L) := by
  rw [isSymmetricMultilinear_iff]
  intro τ v
  simp only [symmetrizeMultilinear_apply]
  congr 1
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), L (fun i ↦ v (τ (σ i)))) =
        ∑ σ : Equiv.Perm (Fin n), L (fun i ↦ v ((τ * σ) i)) := rfl
  rw [hsum]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun ρ : Equiv.Perm (Fin n) ↦ L (fun i ↦ v (ρ i)))

end Polarization

/-- The polarization functional reconstructing a symmetric $n$-multilinear map from a map
$P : V \to W$:
$$(\mathrm{polarize}\,n\,P)(v_1, \dots, v_n) =
  \frac{1}{2^n n!} \sum_{\varepsilon \in \{\pm 1\}^n}
    \Big(\prod_{i=1}^n \varepsilon_i\Big) P\Big(\sum_{i=1}^n \varepsilon_i v_i\Big).$$ -/
@[expose]
def polarize (𝕜 : Type*) {V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (n : ℕ) (P : V → W) (v : Fin n → V) : W :=
  (((2 : 𝕜) ^ n * (n.factorial : 𝕜))⁻¹) •
    ∑ ε : Fin n → Bool,
      (∏ i : Fin n, pmSign 𝕜 (ε i)) • P (∑ i : Fin n, pmSign 𝕜 (ε i) • v i)

theorem polarize_def {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (n : ℕ) (P : V → W) (v : Fin n → V) :
    polarize 𝕜 n P v =
      (((2 : 𝕜) ^ n * (n.factorial : 𝕜))⁻¹) •
        ∑ ε : Fin n → Bool,
          (∏ i : Fin n, pmSign 𝕜 (ε i)) • P (∑ i : Fin n, pmSign 𝕜 (ε i) • v i) := by
  rfl

section Polarization

variable {𝕜 V W : Type*} [Field 𝕜] [CharZero 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W] {n : ℕ}

/-- Symmetrization fixes every already-symmetric multilinear map. -/
@[simp]
theorem symmetrizeMultilinear_of_isSymmetric
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L) :
    symmetrizeMultilinear L = L := by
  ext v
  have hne : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [symmetrizeMultilinear_apply]
  have hconst : (∑ σ : Equiv.Perm (Fin n), L (fun i ↦ v (σ i))) =
      ∑ _σ : Equiv.Perm (Fin n), L v :=
    Finset.sum_congr rfl fun σ _ ↦ hL.apply_comp_perm σ v
  rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Symmetrization is idempotent. -/
@[simp]
theorem symmetrizeMultilinear_idem (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    symmetrizeMultilinear (symmetrizeMultilinear L) = symmetrizeMultilinear L :=
  symmetrizeMultilinear_of_isSymmetric (isSymmetricMultilinear_symmetrize L)

/-- Symmetrization preserves the induced diagonal polynomial. -/
@[simp]
theorem evalDiag_symmetrizeMultilinear (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W) :
    evalDiag (symmetrizeMultilinear L) = evalDiag L := by
  ext x
  have hne : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [evalDiag_def, symmetrizeMultilinear_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hne, one_smul]
  rfl

/-- Orthogonality of Rademacher products over $\{\pm 1\}^n$: for $f : \mathrm{Fin}\,n \to
\mathrm{Fin}\,n$, the signed sum $\sum_{\varepsilon} (\prod_i \varepsilon_i) (\prod_k
\varepsilon_{f(k)})$ equals $2^n$ when $f$ is bijective and $0$ otherwise. -/
theorem sum_pmSign_prod_eq (f : Fin n → Fin n) :
    (∑ ε : Fin n → Bool,
        (∏ i : Fin n, pmSign 𝕜 (ε i)) * (∏ k : Fin n, pmSign 𝕜 (ε (f k)))) =
      if Function.Bijective f then (2 : 𝕜) ^ n else 0 := by
  classical
  by_cases hbij : Function.Bijective f
  · simp only [hbij, ↓reduceIte]
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
    have hrew : ∀ ε : Fin n → Bool,
        (∏ i : Fin n, pmSign 𝕜 (ε i)) * (∏ k : Fin n, pmSign 𝕜 (ε (f k))) = 1 := by
      intro ε
      have hperm : (∏ k : Fin n, pmSign 𝕜 (ε (f k))) = ∏ i : Fin n, pmSign 𝕜 (ε i) :=
        Equiv.prod_comp σ (fun i ↦ pmSign 𝕜 (ε i))
      rw [hperm, ← Finset.prod_mul_distrib]
      simp [pmSign_mul_self]
    simp [hrew, Fintype.card_pi, Fintype.card_bool]
  · simp only [hbij, ↓reduceIte]
    have hnsurj : ¬ Function.Surjective f :=
      fun hsurj ↦ hbij (Finite.surjective_iff_bijective.mp hsurj)
    rw [Function.Surjective, not_forall] at hnsurj
    rcases hnsurj with ⟨j, hj⟩
    have hj' : ∀ k : Fin n, f k ≠ j := fun k hk ↦ hj ⟨k, hk⟩
    let flipJ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun ε ↦ Function.update ε j (!ε j)
        invFun := fun ε ↦ Function.update ε j (!ε j)
        left_inv := fun ε ↦ by
          ext i
          by_cases hi : i = j <;> simp [hi]
        right_inv := fun ε ↦ by
          ext i
          by_cases hi : i = j <;> simp [hi] }
    let term : (Fin n → Bool) → 𝕜 := fun ε ↦
      (∏ i : Fin n, pmSign 𝕜 (ε i)) * (∏ k : Fin n, pmSign 𝕜 (ε (f k)))
    have hflip : ∀ ε : Fin n → Bool, term (flipJ ε) = -term ε := by
      intro ε
      have hprod2 :
          (∏ k : Fin n, pmSign 𝕜 (flipJ ε (f k))) = ∏ k : Fin n, pmSign 𝕜 (ε (f k)) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        simp [flipJ, Function.update_of_ne (hj' k)]
      have hprod1 :
          (∏ i : Fin n, pmSign 𝕜 (flipJ ε i)) = -(∏ i : Fin n, pmSign 𝕜 (ε i)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ pmSign 𝕜 (ε i)) (Finset.mem_univ j)]
        have herase :
            (∏ i ∈ Finset.univ.erase j, pmSign 𝕜 (flipJ ε i)) =
              ∏ i ∈ Finset.univ.erase j, pmSign 𝕜 (ε i) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          simp [flipJ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [herase]
        simp [flipJ, neg_mul]
      dsimp [term]
      rw [hprod1, hprod2, neg_mul]
    have hsum_eq : (∑ ε : Fin n → Bool, term ε) = -(∑ ε : Fin n → Bool, term ε) := by
      calc
        (∑ ε : Fin n → Bool, term ε) = ∑ ε : Fin n → Bool, term (flipJ ε) :=
          (Equiv.sum_comp flipJ term).symm
        _ = ∑ ε : Fin n → Bool, -term ε := by simp [hflip]
        _ = -(∑ ε : Fin n → Bool, term ε) := Finset.sum_neg_distrib term
    have htwo : (2 : 𝕜) * (∑ ε : Fin n → Bool, term ε) = 0 := by
      calc
        (2 : 𝕜) * (∑ ε : Fin n → Bool, term ε)
            = (∑ ε : Fin n → Bool, term ε) + (∑ ε : Fin n → Bool, term ε) := two_mul _
        _ = -(∑ ε : Fin n → Bool, term ε) + (∑ ε : Fin n → Bool, term ε) := by
          nth_rw 1 [hsum_eq]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Polarization Identity**: polarizing the diagonal polynomial `evalDiag L` of any
$n$-multilinear map $L : V^n \to W$ recovers its symmetrization `symmetrizeMultilinear L`. -/
theorem polarize_evalDiag (L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W)
    (v : Fin n → V) :
    polarize 𝕜 n (evalDiag L) v = symmetrizeMultilinear L v := by
  classical
  have hexpand :
      (∑ ε : Fin n → Bool,
          (∏ i : Fin n, pmSign 𝕜 (ε i)) •
            evalDiag L (∑ j : Fin n, pmSign 𝕜 (ε j) • v j)) =
        (2 : 𝕜) ^ n • ∑ σ : Equiv.Perm (Fin n), L (fun k ↦ v (σ k)) := by
    have h1 : ∀ ε : Fin n → Bool,
        evalDiag L (∑ j : Fin n, pmSign 𝕜 (ε j) • v j) =
          ∑ f : Fin n → Fin n, (∏ k : Fin n, pmSign 𝕜 (ε (f k))) • L (fun k ↦ v (f k)) := by
      intro ε
      rw [evalDiag_def, L.map_sum]
      refine Finset.sum_congr rfl ?_
      intro f _
      exact L.map_smul_univ (fun k ↦ pmSign 𝕜 (ε (f k))) (fun k ↦ v (f k))
    simp_rw [h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 :
        (∑ f : Fin n → Fin n,
            ∑ ε : Fin n → Bool,
              ((∏ i : Fin n, pmSign 𝕜 (ε i)) * (∏ k : Fin n, pmSign 𝕜 (ε (f k)))) •
                L (fun k ↦ v (f k))) =
          ∑ f : Fin n → Fin n,
            if Function.Bijective f then (2 : 𝕜) ^ n • L (fun k ↦ v (f k)) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro f _
      rw [← Finset.sum_smul, sum_pmSign_prod_eq]
      split_ifs <;> simp
    rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n))
      ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ₁ _ σ₂ _ h
      exact DFunLike.coe_injective h
    · intro f hf
      have hbf : Function.Bijective f := (Finset.mem_filter.mp hf).2
      refine ⟨Equiv.ofBijective f hbf, Finset.mem_univ _, ?_⟩
      ext k
      rfl
    · intro _ _
      rfl
  rw [polarize_def, hexpand, symmetrizeMultilinear_apply, smul_smul]
  congr 1
  have h2ne : (2 : 𝕜) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]

/-- Polarizing the diagonal polynomial of a symmetric multilinear map $L$ recovers $L$ itself. -/
theorem polarize_evalDiag_of_isSymmetric
    {L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W} (hL : IsSymmetricMultilinear L)
    (v : Fin n → V) :
    polarize 𝕜 n (evalDiag L) v = L v := by
  rw [polarize_evalDiag, symmetrizeMultilinear_of_isSymmetric hL]

/-- Two symmetric $n$-multilinear maps with the same diagonal evaluation are equal. -/
theorem eq_of_isSymmetricMultilinear_of_evalDiag_eq
    {L₁ L₂ : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W}
    (h₁ : IsSymmetricMultilinear L₁) (h₂ : IsSymmetricMultilinear L₂)
    (heq : evalDiag L₁ = evalDiag L₂) :
    L₁ = L₂ := by
  ext v
  rw [← polarize_evalDiag_of_isSymmetric h₁ v, heq, polarize_evalDiag_of_isSymmetric h₂ v]

/-- **Existence and uniqueness of $\widecheck{P}$**: every $n$-homogeneous polynomial $P : V \to W$
is induced by a unique symmetric $n$-multilinear map. -/
theorem IsHomogeneousPoly.existsUnique_isSymmetricMultilinear
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) :
    ∃! L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W,
      IsSymmetricMultilinear L ∧ evalDiag L = P := by
  rcases hP with ⟨L₀, rfl⟩
  refine ⟨symmetrizeMultilinear L₀,
    ⟨isSymmetricMultilinear_symmetrize L₀, evalDiag_symmetrizeMultilinear L₀⟩, ?_⟩
  rintro L' ⟨hL'symm, hL'diag⟩
  exact eq_of_isSymmetricMultilinear_of_evalDiag_eq
    hL'symm (isSymmetricMultilinear_symmetrize L₀)
    (hL'diag.trans (evalDiag_symmetrizeMultilinear L₀).symm)

/-- The unique symmetric $n$-multilinear map $\widecheck{P} : V^n \to W$ inducing an
$n$-homogeneous polynomial $P : V \to W$. -/
def IsHomogeneousPoly.inducingSymm {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) :
    MultilinearMap (RingHom.id 𝕜) (fun _ : Fin n ↦ V) W :=
  hP.existsUnique_isSymmetricMultilinear.choose

theorem IsHomogeneousPoly.isSymmetricMultilinear_inducingSymm
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) :
    IsSymmetricMultilinear hP.inducingSymm :=
  hP.existsUnique_isSymmetricMultilinear.choose_spec.1.1

@[simp]
theorem IsHomogeneousPoly.evalDiag_inducingSymm
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) :
    evalDiag hP.inducingSymm = P :=
  hP.existsUnique_isSymmetricMultilinear.choose_spec.1.2

@[simp]
theorem IsHomogeneousPoly.inducingSymm_apply_diag
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) (x : V) :
    hP.inducingSymm (fun _ ↦ x) = P x :=
  congr_fun hP.evalDiag_inducingSymm x

/-- Explicit formula for $\widecheck{P}$ via polarization. -/
theorem IsHomogeneousPoly.inducingSymm_eq_polarize
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) (v : Fin n → V) :
    hP.inducingSymm v = polarize 𝕜 n P v := by
  conv_rhs => rw [← hP.evalDiag_inducingSymm]
  exact (polarize_evalDiag_of_isSymmetric hP.isSymmetricMultilinear_inducingSymm v).symm

/-- **Binomial Taylor expansion** for an $n$-homogeneous polynomial $P : V \to W$:
$$P(x + y) = \sum_{k=0}^n \binom{n}{k} \widecheck{P}(\underbrace{x, \dots, x}_{k},
  \underbrace{y, \dots, y}_{n - k}).$$ -/
theorem IsHomogeneousPoly.apply_add_eq_sum_choose
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) (x y : V) :
    P (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : 𝕜) • hP.inducingSymm (splitBlockTuple n k x y) := by
  classical
  let L := hP.inducingSymm
  have hsymm : IsSymmetricMultilinear L := hP.isSymmetricMultilinear_inducingSymm
  have hxy : x + y = ∑ b : Bool, (if b then x else y) := by
    simp
  calc
    P (x + y) = L (fun _ : Fin n ↦ x + y) := (hP.inducingSymm_apply_diag (x + y)).symm
    _ = L (fun _ : Fin n ↦ ∑ b : Bool, (if b then x else y)) := by rw [hxy]
    _ = ∑ s : Fin n → Bool, L (fun i ↦ if s i then x else y) := L.map_sum _
    _ = ∑ s : Fin n → Bool,
          L (splitBlockTuple n (Finset.univ.filter (fun i : Fin n ↦ s i = true)).card x y) := by
      refine Finset.sum_congr rfl ?_
      intro s _
      exact hsymm.apply_ite_eq_splitBlockTuple s x y
    _ = ∑ A : Finset (Fin n), L (splitBlockTuple n A.card x y) := by
      refine Finset.sum_bij
        (fun (s : Fin n → Bool) _ ↦ Finset.univ.filter (fun i : Fin n ↦ s i = true))
        ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro s₁ _ s₂ _ h
        ext i
        have hmem := Finset.ext_iff.mp h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hs₁ : s₁ i <;> cases hs₂ : s₂ i <;> simp_all
      · intro A _
        refine ⟨fun i ↦ decide (i ∈ A), Finset.mem_univ _, ?_⟩
        ext i
        simp
      · intro _ _
        rfl
    _ = ∑ k ∈ Finset.range (n + 1),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = k),
            L (splitBlockTuple n A.card x y) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to ?_ _
      intro A _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A))
    _ = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : 𝕜) • L (splitBlockTuple n k x y) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      have hcongr :
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = k),
              L (splitBlockTuple n A.card x y)) =
            ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              L (splitBlockTuple n k x y) := by
        refine Finset.sum_bij (fun A _ ↦ A) ?_ ?_ ?_ ?_
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          simp [Finset.mem_powersetCard, hA]
        · intro _ _ _ _ h
          exact h
        · intro A hA
          rw [Finset.mem_powersetCard] at hA
          exact ⟨A, by simp [hA.2], rfl⟩
        · intro A hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          rw [hA]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜]

/-- **Difference expansion** for an $n$-homogeneous polynomial $P : V \to W$:
$$P(v) - P(w) = \sum_{k=0}^{n-1} \binom{n}{k}
  \widecheck{P}(\underbrace{w, \dots, w}_{k}, \underbrace{v - w, \dots, v - w}_{n - k}).$$ -/
theorem IsHomogeneousPoly.apply_sub_apply_eq_sum_choose
    {P : V → W} (hP : IsHomogeneousPoly 𝕜 n P) (v w : V) :
    P v - P w =
      ∑ k ∈ Finset.range n,
        (Nat.choose n k : 𝕜) • hP.inducingSymm (splitBlockTuple n k w (v - w)) := by
  have hadd := hP.apply_add_eq_sum_choose w (v - w)
  rw [add_sub_cancel, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_smul,
    splitBlockTuple_self, hP.inducingSymm_apply_diag] at hadd
  exact sub_eq_of_eq_add hadd

end Polarization

/-! ### 3. Multiplicative grading and continuous homogeneous polynomials -/

section AlgebraAndTopology

/-- Product of an $m$-homogeneous polynomial and an $n$-homogeneous polynomial into a commutative
$\mathbb{K}$-algebra $A$ is an $(m + n)$-homogeneous polynomial. -/
theorem IsHomogeneousPoly.mul {𝕜 V A : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [CommSemiring A] [Algebra 𝕜 A]
    {m n : ℕ} {P Q : V → A}
    (hP : IsHomogeneousPoly 𝕜 m P) (hQ : IsHomogeneousPoly 𝕜 n Q) :
    IsHomogeneousPoly 𝕜 (m + n) (fun x ↦ P x * Q x) := by
  rcases hP with ⟨L₁, rfl⟩
  rcases hQ with ⟨L₂, rfl⟩
  let Lprod : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin m ⊕ Fin n ↦ V) A :=
    { toFun := fun v ↦ L₁ (fun i ↦ v (Sum.inl i)) * L₂ (fun j ↦ v (Sum.inr j))
      map_update_add' := fun v idx a b ↦ by
        cases idx with
        | inl i =>
          have h1 : (fun i' ↦ Function.update v (Sum.inl i) (a + b) (Sum.inl i')) =
              Function.update (fun i' ↦ v (Sum.inl i')) i (a + b) := by
            ext i'
            by_cases h : i' = i <;> simp [h]
          have h1a : (fun i' ↦ Function.update v (Sum.inl i) a (Sum.inl i')) =
              Function.update (fun i' ↦ v (Sum.inl i')) i a := by
            ext i'
            by_cases h : i' = i <;> simp [h]
          have h1b : (fun i' ↦ Function.update v (Sum.inl i) b (Sum.inl i')) =
              Function.update (fun i' ↦ v (Sum.inl i')) i b := by
            ext i'
            by_cases h : i' = i <;> simp [h]
          have h2 : (fun j' ↦ Function.update v (Sum.inl i) (a + b) (Sum.inr j')) =
              fun j' ↦ v (Sum.inr j') := by
            ext j'
            simp
          have h2a : (fun j' ↦ Function.update v (Sum.inl i) a (Sum.inr j')) =
              fun j' ↦ v (Sum.inr j') := by
            ext j'
            simp
          have h2b : (fun j' ↦ Function.update v (Sum.inl i) b (Sum.inr j')) =
              fun j' ↦ v (Sum.inr j') := by
            ext j'
            simp
          rw [h1, h2, h1a, h2a, h1b, h2b, L₁.map_update_add, add_mul]
        | inr j =>
          have h1 : (fun i' ↦ Function.update v (Sum.inr j) (a + b) (Sum.inl i')) =
              fun i' ↦ v (Sum.inl i') := by
            ext i'
            simp
          have h1a : (fun i' ↦ Function.update v (Sum.inr j) a (Sum.inl i')) =
              fun i' ↦ v (Sum.inl i') := by
            ext i'
            simp
          have h1b : (fun i' ↦ Function.update v (Sum.inr j) b (Sum.inl i')) =
              fun i' ↦ v (Sum.inl i') := by
            ext i'
            simp
          have h2 : (fun j' ↦ Function.update v (Sum.inr j) (a + b) (Sum.inr j')) =
              Function.update (fun j' ↦ v (Sum.inr j')) j (a + b) := by
            ext j'
            by_cases h : j' = j <;> simp [h]
          have h2a : (fun j' ↦ Function.update v (Sum.inr j) a (Sum.inr j')) =
              Function.update (fun j' ↦ v (Sum.inr j')) j a := by
            ext j'
            by_cases h : j' = j <;> simp [h]
          have h2b : (fun j' ↦ Function.update v (Sum.inr j) b (Sum.inr j')) =
              Function.update (fun j' ↦ v (Sum.inr j')) j b := by
            ext j'
            by_cases h : j' = j <;> simp [h]
          rw [h1, h2, h1a, h2a, h1b, h2b, L₂.map_update_add, mul_add]
      map_update_smul' := fun v idx c a ↦ by
        cases idx with
        | inl i =>
          have h1 : (fun i' ↦ Function.update v (Sum.inl i) (c • a) (Sum.inl i')) =
              Function.update (fun i' ↦ v (Sum.inl i')) i (c • a) := by
            ext i'
            by_cases h : i' = i <;> simp [h]
          have h1a : (fun i' ↦ Function.update v (Sum.inl i) a (Sum.inl i')) =
              Function.update (fun i' ↦ v (Sum.inl i')) i a := by
            ext i'
            by_cases h : i' = i <;> simp [h]
          have h2 : (fun j' ↦ Function.update v (Sum.inl i) (c • a) (Sum.inr j')) =
              fun j' ↦ v (Sum.inr j') := by
            ext j'
            simp
          have h2a : (fun j' ↦ Function.update v (Sum.inl i) a (Sum.inr j')) =
              fun j' ↦ v (Sum.inr j') := by
            ext j'
            simp
          rw [h1, h2, h1a, h2a, L₁.map_update_smul, smul_mul_assoc]
        | inr j =>
          have h1 : (fun i' ↦ Function.update v (Sum.inr j) (c • a) (Sum.inl i')) =
              fun i' ↦ v (Sum.inl i') := by
            ext i'
            simp
          have h1a : (fun i' ↦ Function.update v (Sum.inr j) a (Sum.inl i')) =
              fun i' ↦ v (Sum.inl i') := by
            ext i'
            simp
          have h2 : (fun j' ↦ Function.update v (Sum.inr j) (c • a) (Sum.inr j')) =
              Function.update (fun j' ↦ v (Sum.inr j')) j (c • a) := by
            ext j'
            by_cases h : j' = j <;> simp [h]
          have h2a : (fun j' ↦ Function.update v (Sum.inr j) a (Sum.inr j')) =
              Function.update (fun j' ↦ v (Sum.inr j')) j a := by
            ext j'
            by_cases h : j' = j <;> simp [h]
          rw [h1, h2, h1a, h2a, L₂.map_update_smul, mul_smul_comm] }
  refine ⟨Lprod.domDomCongr finSumFinEquiv, ?_⟩
  ext x
  rfl

/-- A continuous $n$-homogeneous polynomial $P : V \to W$ between topological modules. -/
@[expose]
def IsContinuousHomogeneousPoly (𝕜 : Type*) {V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    (n : ℕ) (P : V → W) : Prop :=
  IsHomogeneousPoly 𝕜 n P ∧ Continuous P

theorem isContinuousHomogeneousPoly_def (𝕜 : Type*) {V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    (n : ℕ) (P : V → W) :
    IsContinuousHomogeneousPoly 𝕜 n P = (IsHomogeneousPoly 𝕜 n P ∧ Continuous P) := by
  rfl

theorem isContinuousHomogeneousPoly_iff {𝕜 V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    {n : ℕ} {P : V → W} :
    IsContinuousHomogeneousPoly 𝕜 n P ↔ IsHomogeneousPoly 𝕜 n P ∧ Continuous P :=
  Iff.rfl

/-- Every continuous $n$-multilinear map induces a continuous $n$-homogeneous polynomial along the
diagonal. -/
theorem isContinuousHomogeneousPoly_of_continuousMultilinearMap
    {𝕜 V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    {n : ℕ} (L : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ V) W) :
    IsContinuousHomogeneousPoly 𝕜 n (fun x ↦ L (fun _ ↦ x)) :=
  ⟨⟨L.toMultilinearMap, rfl⟩, L.cont.comp (continuous_pi fun _ ↦ continuous_id)⟩

/-- Every continuous linear map $f : V \to_L W$ is a continuous $1$-homogeneous polynomial. -/
theorem isContinuousHomogeneousPoly_one_of_continuousLinearMap
    {𝕜 V W : Type*} [CommSemiring 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    (f : V →L[𝕜] W) :
    IsContinuousHomogeneousPoly 𝕜 1 f := by
  let L : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin 1 ↦ V) W :=
    { toFun := fun v ↦ f (v 0)
      map_update_add' := fun v i a b ↦ by
        rw [Subsingleton.elim i 0]
        simp
      map_update_smul' := fun v i c a ↦ by
        rw [Subsingleton.elim i 0]
        simp }
  exact ⟨⟨L, rfl⟩, f.continuous⟩

/-- The $\mathbb{K}$-submodule of continuous $n$-homogeneous polynomials $V \to W$. -/
@[expose]
def continuousHomogeneousPolySubmodule (𝕜 V W : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul 𝕜 W] (n : ℕ) :
    Submodule 𝕜 (V → W) where
  carrier := {P : V → W | IsContinuousHomogeneousPoly 𝕜 n P}
  zero_mem' := ⟨IsHomogeneousPoly.zero, continuous_const⟩
  add_mem' hP hQ := ⟨hP.1.add hQ.1, hP.2.add hQ.2⟩
  smul_mem' c _ hP := ⟨hP.1.smul c, hP.2.const_smul c⟩

@[simp]
theorem mem_continuousHomogeneousPolySubmodule_iff {𝕜 V W : Type*} [CommSemiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommMonoid W] [Module 𝕜 W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul 𝕜 W] {n : ℕ} {P : V → W} :
    P ∈ continuousHomogeneousPolySubmodule 𝕜 V W n ↔ IsContinuousHomogeneousPoly 𝕜 n P :=
  Iff.rfl

end AlgebraAndTopology

end LocallyConvex
