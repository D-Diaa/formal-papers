module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.Basic

import TauCeti.LinearAlgebra.SymmetricAlgebra.Trace

/-!
# Effective Mixed Action on `Sym² W × (W ⊗ Λ)` and Involution Eigenspaces on `Sym² Λ`

Two reusable linear-algebraic pillars extending `SymmetricSquare.Basic` to toroidal boundary strata
of moduli spaces of polarized abelian varieties:

* **Effective mixed action (Lemma 1.2 of Armstrong & Shepherd-Barron)**: over any integral domain
  `R`, a nontrivial free `R`-module `W`, and an arbitrary `R`-module `Λ`, `(f, g)` acts trivially
  on `Sym²_R W × (W ⊗_R Λ)` iff `(f, g) = (id, id)` or `(-id, -id)`, with zero hypothesis on
  `char(R)` or freeness of `Λ`. Packaged as `Representation.toroidalBaseRepresentation` with its
  kernel and dimension formula `finrank_toroidalBaseSpace`.
* **Involution eigenspaces and fixed-basis obstruction on `Sym²_K Λ`**: over a field `K` with
  `2 ≠ 0`, an involution `g` on a finite-dimensional space `Λ` splits `Λ` into complementary `±1`
  eigenspaces of dimensions `a, b` (`a + b = finrank K Λ`), induces an involution on `Sym²_K Λ`
  invariant under `g ↦ -g`, with `dim (Sym² Λ)⁺ = (a + 1).choose 2 + (b + 1).choose 2` and
  `dim (Sym² Λ)⁻ = a * b`. For a reflection (`a = 1` or `b = 1`), `dim (Sym² Λ)⁻ = r - 1`, so for
  `r ≥ 4` no linearly independent family in `Sym²_K Λ` contains `(r + 1).choose 2 - 2` fixed
  vectors; at `r = 3`, `diag(1, -1, -1)` on `Fin 3 → ℚ` fixes `4 = (3 + 1).choose 2 - 2` basis
  elements.

## Main declarations

In `TauCeti.SymmetricAlgebra`:
* `homogeneousSubmoduleMapₛₗ_id`, `homogeneousSubmoduleMapₛₗ_comp`,
  `homogeneousSubmoduleMapₛₗ_comp_self_eq_id`, `homogeneousSubmoduleMapₛₗ_two_neg`,
  `finrank_homogeneousSubmodule_two`: functoriality, sign-invariance, and rank of `Sym²`.
* `homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff`: kernel criterion on `Sym²_R W × (W ⊗_R Λ)`.
* `isCompl_ker_sub_id_ker_add_id_of_involutive`,
  `finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive`: eigenspace splitting when `2 ≠ 0`.
* `finrank_neg_eigenspace_sym2_of_involutive`, `finrank_pos_eigenspace_sym2_of_involutive`,
  `finrank_neg_eigenspace_sym2_of_reflection`, `finrank_pos_eigenspace_sym2_of_reflection`:
  eigenspace dimension formulas for `Sym²(g)` and their reflection specialization.
* `card_fixed_linearIndependent_le_finrank_pos`, `not_card_fixed_basis_ge_choose_sub_two`:
  fixed-basis obstruction for `4 ≤ finrank K Λ`.
* `ratSpacePosNegNegEquiv`, `exists_reflection_fixed_basis_rank_three`: sharpness witness (`r = 3`).
* `mixedAction_kernel_witness_rat`: positive/negative witness on `W = ℚ`, `Λ = Fin 2 → ℚ`.

In `Representation`:
* `toroidalBaseRepresentation`, `toroidalBaseRepresentation_def`,
  `toroidalBaseRepresentation_apply`, `mem_ker_toroidalBaseRepresentation_iff`,
  `finrank_toroidalBaseSpace`, `toroidalBaseRepresentation_witness_rat`.
-/

public section

open scoped TensorProduct

namespace TauCeti.SymmetricAlgebra

section Functoriality

variable {R : Type*} [CommSemiring R]

/-- The degree-`n` symmetric-power map of the identity endomorphism is the identity. -/
theorem homogeneousSubmoduleMapₛₗ_id {V : Type*} [AddCommMonoid V] [Module R V] (n : ℕ) :
    homogeneousSubmoduleMapₛₗ (LinearMap.id : V →ₗ[R] V) n = LinearMap.id := by
  ext x; simp [_root_.SymmetricAlgebra.mapₛₗ_eq_map]

/-- The degree-`n` symmetric-power map is functorial under composition of linear maps. -/
theorem homogeneousSubmoduleMapₛₗ_comp {U V W : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (g : V →ₗ[R] W) (f : U →ₗ[R] V) (n : ℕ) :
    homogeneousSubmoduleMapₛₗ (g.comp f) n =
      (homogeneousSubmoduleMapₛₗ g n).comp (homogeneousSubmoduleMapₛₗ f n) := by
  ext x
  simp only [LinearMap.comp_apply, coe_homogeneousSubmoduleMapₛₗ_apply]
  exact (RingHom.congr_fun
    (_root_.SymmetricAlgebra.mapₛₗ_comp_mapₛₗ f g (g.comp f) (fun _ ↦ rfl) (fun _ ↦ rfl))
    x.1).symm

/-- The degree-`n` symmetric-power map induced by a linear involution is again an involution. -/
theorem homogeneousSubmoduleMapₛₗ_comp_self_eq_id {V : Type*} [AddCommMonoid V] [Module R V]
    {g : V →ₗ[R] V} (hg : g.comp g = LinearMap.id) (n : ℕ) :
    (homogeneousSubmoduleMapₛₗ g n).comp (homogeneousSubmoduleMapₛₗ g n) = LinearMap.id := by
  rw [← homogeneousSubmoduleMapₛₗ_comp, hg, homogeneousSubmoduleMapₛₗ_id]

/-- The rank of `Sym²_R W` for a finite free module `W` is `(finrank R W + 1).choose 2`. -/
theorem finrank_homogeneousSubmodule_two {W : Type*} [StrongRankCondition R]
    [AddCommMonoid W] [Module R W] [Module.Free R W] [Module.Finite R W] :
    Module.finrank R (homogeneousSubmodule R W 2) = (Module.finrank R W + 1).choose 2 := by
  rw [finrank_homogeneousSubmodule]
  cases Module.finrank R W with
  | zero => simp [Nat.multichoose_zero_succ]
  | succ k => simp [Nat.multichoose_eq]

end Functoriality

/-- Negating a linear map leaves its induced degree-two symmetric-power map unchanged. -/
theorem homogeneousSubmoduleMapₛₗ_two_neg {R U V : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] (f : U →ₗ[R] V) :
    homogeneousSubmoduleMapₛₗ (-f) 2 = homogeneousSubmoduleMapₛₗ f 2 := by
  have hneg : -f = (-LinearMap.id : V →ₗ[R] V).comp f := by ext x; simp
  rw [hneg, homogeneousSubmoduleMapₛₗ_comp, homogeneousSubmoduleMapₛₗ_two_neg_id,
    LinearMap.id_comp]

section MixedKernel

variable {R W Λ : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup W] [Module R W] [Module.Free R W] [Nontrivial W]
  [AddCommGroup Λ] [Module R Λ]

/-- **Characteristic-free effective action on `Sym²_R W × (W ⊗_R Λ)`.** Over any integral domain
`R`, given a nontrivial free `R`-module `W` and an arbitrary `R`-module `Λ`, `(f, g)` acts as the
identity on both `Sym²_R W` and `W ⊗_R Λ` iff `(f, g) = (id, id)` or `(-id, -id)`. -/
theorem homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff
    (f : W →ₗ[R] W) (g : Λ →ₗ[R] Λ) :
    (homogeneousSubmoduleMapₛₗ f 2 = LinearMap.id ∧ TensorProduct.map f g = LinearMap.id) ↔
      (f = LinearMap.id ∧ g = LinearMap.id) ∨ (f = -LinearMap.id ∧ g = -LinearMap.id) := by
  refine ⟨fun ⟨hsym, htens⟩ ↦ ?_, ?_⟩
  · let b := Module.Free.chooseBasis R W
    have hne : Nonempty (Module.Free.ChooseBasisIndex R W) := by
      by_contra hE
      have : IsEmpty (Module.Free.ChooseBasisIndex R W) := not_nonempty_iff.mp hE
      obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
      exact hw (b.repr.injective (Subsingleton.elim _ _))
    obtain ⟨i₀⟩ := hne
    let φ : (W ⊗[R] Λ) →ₗ[R] Λ :=
      (TensorProduct.lid R Λ).toLinearMap ∘ₗ TensorProduct.map (b.coord i₀) LinearMap.id
    have hstep (l : Λ) : b.coord i₀ (f (b i₀)) • g l = l := by
      simpa [φ, b.coord_apply] using congrArg φ (LinearMap.congr_fun htens (b i₀ ⊗ₜ[R] l))
    rcases (homogeneousSubmoduleMapₛₗ_two_eq_id_iff f).mp hsym with rfl | rfl
    · exact Or.inl ⟨rfl, LinearMap.ext fun l ↦ by simpa [b.coord_apply] using hstep l⟩
    · exact Or.inr ⟨rfl, LinearMap.ext fun l ↦
        neg_eq_iff_eq_neg.mp (by simpa [b.coord_apply] using hstep l)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨homogeneousSubmoduleMapₛₗ_two_id, TensorProduct.ext' fun _ _ ↦ by simp⟩
    · exact ⟨homogeneousSubmoduleMapₛₗ_two_neg_id,
        TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul]⟩

end MixedKernel

section InvolutionSplitting

variable {K Λ : Type*} [Field K] [AddCommGroup Λ] [Module K Λ]

/-- Over a field `K` with `2 ≠ 0`, a linear involution `g` splits `Λ` into the complementary `+1`
eigenspace `ker (g - id)` and `-1` eigenspace `ker (g + id)`. -/
theorem isCompl_ker_sub_id_ker_add_id_of_involutive (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ}
    (hg : g.comp g = LinearMap.id) :
    IsCompl (LinearMap.ker (g - LinearMap.id)) (LinearMap.ker (g + LinearMap.id)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxpos hxneg
    have hp : g x = x := sub_eq_zero.mp (by simpa using hxpos)
    have hn : g x = -x := eq_neg_of_add_eq_zero_left (by simpa using hxneg)
    exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hp.symm.trans hn) :
      (2 : K) • x = 0)).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hgg : g (g x) = x := LinearMap.congr_fun hg x
    refine Submodule.mem_sup.mpr ⟨(2 : K)⁻¹ • (x + g x), ?_, (2 : K)⁻¹ • (x - g x), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, map_smul,
        map_add, hgg, add_comm]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hgg,
        ← smul_add, show (g x - x) + (x - g x) = 0 by abel, smul_zero]
    · rw [← smul_add, show (x + g x) + (x - g x) = (2 : K) • x by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- For a linear involution `g` on a finite-dimensional space `Λ` over a field `K` with `2 ≠ 0`,
the dimensions of the `+1` and `-1` eigenspaces sum to `finrank K Λ`. -/
theorem finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id) :
    Module.finrank K (LinearMap.ker (g - LinearMap.id)) +
        Module.finrank K (LinearMap.ker (g + LinearMap.id)) =
      Module.finrank K Λ := by
  have hc := isCompl_ker_sub_id_ker_add_id_of_involutive h2 hg
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hc.sup_eq_top, hc.inf_eq_bot,
    finrank_top, finrank_bot, add_zero]

private lemma choose_two_add_choose_two_add_mul (a b : ℕ) :
    (a + 1).choose 2 + (b + 1).choose 2 + a * b = (a + b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ (b + 1),
      Nat.choose_succ_succ (a + b + 1), Nat.choose_one_right, Nat.choose_one_right]; linarith

private lemma ker_sub_smul_eq_span_of_diag {M σ : Type*} [AddCommGroup M] [Module K M]
    (B : Module.Basis σ K M) (T : M →ₗ[K] M) (μ : σ → K)
    (hT : ∀ s, T (B s) = μ s • B s) (c : K) :
    LinearMap.ker (T - c • LinearMap.id) =
      Submodule.span K (Set.range fun s : {s : σ // μ s = c} ↦ B s.1) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨⟨s, hs⟩, h⟩ ↦ h ▸ by
    simp [LinearMap.mem_ker, hT s, hs])
  intro x hx
  have hcoord (s : σ) : B.repr (T x) s = μ s * B.repr x s := by
    have hlin : (B.coord s).comp T = μ s • B.coord s := B.ext fun t ↦ by
      classical
      by_cases h : t = s
      · subst h; simp [hT]
      · simp [hT, B.coord_apply, B.repr_self, h]
    simpa [B.coord_apply] using LinearMap.congr_fun hlin x
  have hx' : T x = c • x := sub_eq_zero.mp (by simpa using hx)
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun s hs ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, ?_⟩, rfl⟩)
  by_contra hne
  have h1 : μ s * B.repr x s = c * B.repr x s := by
    rw [← hcoord s, hx', map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact (Finsupp.mem_support_iff.mp hs)
    ((mul_eq_zero.mp (by linear_combination h1 : (μ s - c) * B.repr x s = 0)).resolve_left
      (sub_ne_zero.mpr hne))

private lemma finrank_ker_sub_smul_of_diag {M σ : Type*} [AddCommGroup M] [Module K M]
    [Fintype σ] [DecidableEq K] (B : Module.Basis σ K M) (T : M →ₗ[K] M) (μ : σ → K)
    (hT : ∀ s, T (B s) = μ s • B s) (c : K) :
    Module.finrank K (LinearMap.ker (T - c • LinearMap.id)) =
      Fintype.card {s : σ // μ s = c} := by
  rw [ker_sub_smul_eq_span_of_diag B T μ hT c]
  exact finrank_span_eq_card (B.linearIndependent.comp Subtype.val Subtype.val_injective)

/-- **Eigenspace dimension (`-1` eigenspace) of `Sym²(g)` for an involution `g`.** Over a field `K`
with `2 ≠ 0`, `dim ker (Sym²(g) + id) = dim ker (g - id) * dim ker (g + id)`. -/
theorem finrank_neg_eigenspace_sym2_of_involutive [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id) :
    Module.finrank K (LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 + LinearMap.id)) =
      Module.finrank K (LinearMap.ker (g - LinearMap.id)) *
        Module.finrank K (LinearMap.ker (g + LinearMap.id)) := by
  classical
  let Epos := LinearMap.ker (g - LinearMap.id)
  let Eneg := LinearMap.ker (g + LinearMap.id)
  let a := Module.finrank K Epos
  let b := Module.finrank K Eneg
  let bpos := Module.finBasis K Epos
  let bneg := Module.finBasis K Eneg
  let e := (bpos.prod bneg).map
    (Submodule.prodEquivOfIsCompl Epos Eneg (isCompl_ker_sub_id_ker_add_id_of_involutive h2 hg))
  let sgn : Fin a ⊕ Fin b → K := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have he (i : Fin a ⊕ Fin b) : g (e i) = sgn i • e i := by
    rcases i with i | j
    · simp [e, sgn, sub_eq_zero.mp (LinearMap.mem_ker.mp (bpos i).2)]
    · simp [e, sgn, eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (bneg j).2)]
  let μ : Sym (Fin a ⊕ Fin b) 2 → K := fun s ↦ ((s : Multiset _).map sgn).prod
  have hB (s) : homogeneousSubmoduleMapₛₗ g 2 (e.symmetricAlgebraHomogeneous 2 s) =
      μ s • e.symmetricAlgebraHomogeneous 2 s :=
    e.homogeneousSubmoduleMapₛₗ_symmetricAlgebraHomogeneous_of_apply g sgn he 2 s
  rw [show homogeneousSubmoduleMapₛₗ g 2 + LinearMap.id =
      homogeneousSubmoduleMapₛₗ g 2 - (-1 : K) • LinearMap.id by ext x; simp,
    finrank_ker_sub_smul_of_diag (e.symmetricAlgebraHomogeneous 2) _ μ hB (-1)]
  let φ : Fin a × Fin b → {s : Sym (Fin a ⊕ Fin b) 2 // μ s = -1} := fun p ↦
    ⟨Sum.inl p.1 ::ₛ Sum.inr p.2 ::ₛ ∅, by
      change (Multiset.map sgn (Sum.inl p.1 ::ₘ Sum.inr p.2 ::ₘ 0)).prod = -1; simp [sgn]⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hval : (Sum.inl i₁ ::ₘ Sum.inr j₁ ::ₘ (0 : Multiset _)) =
          Sum.inl i₂ ::ₘ Sum.inr j₂ ::ₘ 0 := congrArg (fun x ↦ (x.1 : Sym _ 2).1) h
      have hi : Sum.inl i₁ ∈ (Sum.inl i₂ ::ₘ Sum.inr j₂ ::ₘ (0 : Multiset _)) := hval ▸ by simp
      have hj : Sum.inr j₁ ∈ (Sum.inl i₂ ::ₘ Sum.inr j₂ ::ₘ (0 : Multiset _)) := hval ▸ by simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq, false_or] at hi hj
      exact Prod.ext hi hj
    · rintro ⟨⟨m, hm⟩, hμ⟩
      obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp hm
      have hprod : sgn x * sgn y = -1 := by simpa [μ] using hμ
      have hne1 : (1 : K) ≠ -1 := fun h1 ↦ h2 (by linear_combination h1)
      rcases x with i | j <;> rcases y with i' | j'
      · exact absurd (by simpa [sgn] using hprod) hne1
      · exact ⟨(i, j'), Subtype.ext (Subtype.ext rfl)⟩
      · exact ⟨(i', j), Subtype.ext (Subtype.ext (Multiset.pair_comm (Sum.inl i') (Sum.inr j)))⟩
      · exact absurd (by simpa [sgn] using hprod) hne1
  rw [← Fintype.card_of_bijective hφ_bij, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Eigenspace dimension (`+1` eigenspace) of `Sym²(g)` for an involution `g`.** Over a field `K`
with `2 ≠ 0`, `dim ker (Sym²(g) - id) = (a + 1).choose 2 + (b + 1).choose 2` where `a, b` are the
dimensions of `ker (g - id)` and `ker (g + id)`. -/
theorem finrank_pos_eigenspace_sym2_of_involutive [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id) :
    Module.finrank K (LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 - LinearMap.id)) =
      (Module.finrank K (LinearMap.ker (g - LinearMap.id)) + 1).choose 2 +
        (Module.finrank K (LinearMap.ker (g + LinearMap.id)) + 1).choose 2 := by
  have h1 := finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive h2 hg
  have h2' := finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive h2
    (homogeneousSubmoduleMapₛₗ_comp_self_eq_id hg 2)
  have hneg := finrank_neg_eigenspace_sym2_of_involutive h2 hg
  have hcomb := choose_two_add_choose_two_add_mul
    (Module.finrank K (LinearMap.ker (g - LinearMap.id)))
    (Module.finrank K (LinearMap.ker (g + LinearMap.id)))
  rw [finrank_homogeneousSubmodule_two] at h2'; rw [h1] at hcomb; omega

/-- **Reflection specialization (`-1` eigenspace).** If an involution `g` on `Λ` has `+1` or `-1`
eigenspace of dimension `1`, then `dim ker (Sym²(g) + id) = finrank K Λ - 1`. -/
theorem finrank_neg_eigenspace_sym2_of_reflection [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id)
    (hrefl : Module.finrank K (LinearMap.ker (g - LinearMap.id)) = 1 ∨
      Module.finrank K (LinearMap.ker (g + LinearMap.id)) = 1) :
    Module.finrank K (LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 + LinearMap.id)) =
      Module.finrank K Λ - 1 := by
  have hsum := finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive h2 hg
  rw [finrank_neg_eigenspace_sym2_of_involutive h2 hg]
  rcases hrefl with h | h <;> (rw [h] at hsum ⊢; simp only [one_mul, mul_one]; omega)

/-- **Reflection specialization (`+1` eigenspace).** If an involution `g` on `Λ` has `+1` or `-1`
eigenspace of dimension `1`, then `dim (Sym² Λ)⁺ + (r - 1) = (r + 1).choose 2`. -/
theorem finrank_pos_eigenspace_sym2_of_reflection [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id)
    (hrefl : Module.finrank K (LinearMap.ker (g - LinearMap.id)) = 1 ∨
      Module.finrank K (LinearMap.ker (g + LinearMap.id)) = 1) :
    Module.finrank K (LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 - LinearMap.id)) +
        (Module.finrank K Λ - 1) =
      (Module.finrank K Λ + 1).choose 2 := by
  have hsum := finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive h2
    (homogeneousSubmoduleMapₛₗ_comp_self_eq_id hg 2)
  rwa [finrank_neg_eigenspace_sym2_of_reflection h2 hg hrefl,
    finrank_homogeneousSubmodule_two] at hsum

/-- Any finite subset of a linearly independent family in `Sym²_K Λ` fixed by `Sym²(g)` has
cardinality at most `dim ker (Sym²(g) - id)`. -/
theorem card_fixed_linearIndependent_le_finrank_pos [FiniteDimensional K Λ]
    {ι : Type*} (g : Λ →ₗ[K] Λ) {v : ι → homogeneousSubmodule K Λ 2}
    (hv : LinearIndependent K v) (s : Finset ι)
    (hs : ∀ i ∈ s, homogeneousSubmoduleMapₛₗ g 2 (v i) = v i) :
    s.card ≤ Module.finrank K (LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 - LinearMap.id)) := by
  let E := LinearMap.ker (homogeneousSubmoduleMapₛₗ g 2 - LinearMap.id)
  let w : s → E := fun i ↦ ⟨v i.1, sub_eq_zero.mpr (hs i.1 i.2)⟩
  have hw : LinearIndependent K w :=
    LinearIndependent.of_comp E.subtype (hv.comp (fun i : s ↦ i.1) Subtype.val_injective)
  simpa using hw.fintype_card_le_finrank

/-- **Fixed-basis obstruction for reflections in rank `≥ 4`.** Over a field `K` with `2 ≠ 0`, if
`g` is a reflection (`g² = id` with `+1` or `-1` eigenspace of dimension `1`) on a space `Λ` of
dimension `r ≥ 4`, then no finite linearly independent family `v` in `Sym²_K Λ` (in particular no
basis) can contain `(r + 1).choose 2 - 2` elements fixed by `Sym²(g)`. -/
theorem not_card_fixed_basis_ge_choose_sub_two [FiniteDimensional K Λ]
    (h2 : (2 : K) ≠ 0) {g : Λ →ₗ[K] Λ} (hg : g.comp g = LinearMap.id)
    (hrefl : Module.finrank K (LinearMap.ker (g - LinearMap.id)) = 1 ∨
      Module.finrank K (LinearMap.ker (g + LinearMap.id)) = 1)
    (hr : 4 ≤ Module.finrank K Λ) {ι : Type*} [Fintype ι]
    {v : ι → homogeneousSubmodule K Λ 2}
    [DecidablePred fun i ↦ homogeneousSubmoduleMapₛₗ g 2 (v i) = v i]
    (hv : LinearIndependent K v) :
    ¬ ((Module.finrank K Λ + 1).choose 2 - 2 ≤
      (Finset.univ.filter fun i ↦ homogeneousSubmoduleMapₛₗ g 2 (v i) = v i).card) := by
  have hle := card_fixed_linearIndependent_le_finrank_pos g hv
    (Finset.univ.filter fun i ↦ homogeneousSubmoduleMapₛₗ g 2 (v i) = v i)
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have hpos := finrank_pos_eigenspace_sym2_of_reflection h2 hg hrefl; omega

end InvolutionSplitting

section RationalWitnesses

/-- The rational diagonal reflection `(x, y, z) ↦ (x, -y, -z)` on `Fin 3 → ℚ` (`dim E⁺ = 1`,
`dim E⁻ = 2`). -/
def ratSpacePosNegNegEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := if i = 0 then v 0 else -v i
  map_add' u v := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  invFun v i := if i = 0 then v 0 else -v i
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Coordinate formula for `ratSpacePosNegNegEquiv`. -/
theorem ratSpacePosNegNegEquiv_def (v : Fin 3 → ℚ) (i : Fin 3) :
    ratSpacePosNegNegEquiv v i = if i = 0 then v 0 else -v i := (rfl)

@[simp, grind =]
theorem ratSpacePosNegNegEquiv_apply (v : Fin 3 → ℚ) (i : Fin 3) :
    ratSpacePosNegNegEquiv v i = if i = 0 then v 0 else -v i := (rfl)

@[simp, grind =]
theorem ratSpacePosNegNegEquiv_symm : ratSpacePosNegNegEquiv.symm = ratSpacePosNegNegEquiv := by
  ext v i; fin_cases i <;> rfl

/-- **Sharpness witness at rank `3`.** On `Fin 3 → ℚ`, `diag(1, -1, -1)` is an involution with
`dim E⁺ = 1`, `dim E⁻ = 2`, fixing exactly `4 = (3 + 1).choose 2 - 2` standard monomial basis
elements of `Sym²_ℚ (Fin 3 → ℚ)`. -/
theorem exists_reflection_fixed_basis_rank_three :
    ∃ (g : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
      (b : Module.Basis (Sym (Fin 3) 2) ℚ (homogeneousSubmodule ℚ (Fin 3 → ℚ) 2))
      (s : Finset (Sym (Fin 3) 2)),
      g.comp g = LinearMap.id ∧
      Module.finrank ℚ (LinearMap.ker (g - LinearMap.id)) = 1 ∧
      Module.finrank ℚ (LinearMap.ker (g + LinearMap.id)) = 2 ∧
      (∀ i, i ∈ s ↔ homogeneousSubmoduleMapₛₗ g 2 (b i) = b i) ∧
      s.card = (Module.finrank ℚ (Fin 3 → ℚ) + 1).choose 2 - 2 ∧ s.card = 4 := by
  let g := ratSpacePosNegNegEquiv.toLinearMap
  let B := (Pi.basisFun ℚ (Fin 3)).symmetricAlgebraHomogeneous 2
  let sgn : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else -1
  have hg_inv : g.comp g = LinearMap.id := by ext v i; fin_cases i <;> simp [g]
  have hact (k : Fin 3) : g (Pi.basisFun ℚ (Fin 3) k) = sgn k • Pi.basisFun ℚ (Fin 3) k := by
    ext l; fin_cases k <;> fin_cases l <;> simp [g, sgn]
  have hdim_pos : Module.finrank ℚ (LinearMap.ker (g - LinearMap.id)) = 1 := by
    have h1 := finrank_ker_sub_smul_of_diag (Pi.basisFun ℚ (Fin 3)) g sgn hact 1
    rw [one_smul] at h1; rw [h1]; decide
  have hdim_neg : Module.finrank ℚ (LinearMap.ker (g + LinearMap.id)) = 2 := by
    have hsum := finrank_ker_sub_id_add_finrank_ker_add_id_of_involutive (by norm_num) hg_inv
    rw [Module.finrank_fin_fun] at hsum; omega
  let s : Finset (Sym (Fin 3) 2) := {0 ::ₛ 0 ::ₛ ∅, 1 ::ₛ 1 ::ₛ ∅, 2 ::ₛ 2 ::ₛ ∅, 1 ::ₛ 2 ::ₛ ∅}
  have hs_card : s.card = 4 := by decide
  refine ⟨g, B, s, hg_inv, hdim_pos, hdim_neg, fun m ↦ ?_, ?_, hs_card⟩
  · have hfixed : homogeneousSubmoduleMapₛₗ g 2 (B m) = B m ↔
        ((m : Multiset (Fin 3)).map sgn).prod = 1 := by
      rw [(Pi.basisFun ℚ (Fin 3)).homogeneousSubmoduleMapₛₗ_symmetricAlgebraHomogeneous_of_apply
        g sgn hact 2 m]
      refine ⟨fun h ↦ sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right (B.ne_zero m)),
        fun h ↦ by rw [h, one_smul]⟩
      rw [sub_smul, one_smul, sub_eq_zero]; exact h
    rcases m with ⟨t, ht⟩
    obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp ht
    rw [hfixed, show (⟨{i, j}, ht⟩ : Sym (Fin 3) 2) = i ::ₛ j ::ₛ ∅ from Subtype.ext rfl]
    have hprod : (((i ::ₛ j ::ₛ ∅ : Sym (Fin 3) 2) : Multiset (Fin 3)).map sgn).prod =
        sgn i * sgn j := by
      change (Multiset.map sgn (i ::ₘ j ::ₘ 0)).prod = sgn i * sgn j; simp
    have hsgn : sgn i * sgn j = 1 ↔ (i = 0 ↔ j = 0) := by
      fin_cases i <;> fin_cases j <;> norm_num [sgn]
    rw [hprod, hsgn]; fin_cases i <;> fin_cases j <;> decide
  · rw [Module.finrank_fin_fun, hs_card]; decide

/-- Positive and negative witness for `homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff` on
`W = ℚ` and `Λ = Fin 2 → ℚ`. -/
theorem mixedAction_kernel_witness_rat :
    (homogeneousSubmoduleMapₛₗ (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) 2 = LinearMap.id ∧
      TensorProduct.map (-LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (-LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) = LinearMap.id) ∧
    (homogeneousSubmoduleMapₛₗ (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 2 = LinearMap.id ∧
      TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (-LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ≠ LinearMap.id) := by
  refine ⟨(homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff
    (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) (-LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))).mpr
    (Or.inr ⟨rfl, rfl⟩), homogeneousSubmoduleMapₛₗ_two_id, fun h ↦ ?_⟩
  rcases (homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (-LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))).mp
      ⟨homogeneousSubmoduleMapₛₗ_two_id, h⟩ with ⟨_, hneg⟩ | ⟨hneg, _⟩
  · exact absurd (congrFun (LinearMap.congr_fun hneg (fun _ ↦ (1 : ℚ))) 0) (by norm_num)
  · exact absurd (LinearMap.congr_fun hneg (1 : ℚ)) (by norm_num)

end RationalWitnesses

end TauCeti.SymmetricAlgebra

namespace Representation

open TauCeti.SymmetricAlgebra

section ToroidalBase

variable {R G W Λ : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid W] [Module R W] [AddCommMonoid Λ] [Module R Λ]

/-- The toroidal boundary base representation of `G` on `Sym²_R W × (W ⊗_R Λ)` induced by
representations `ρW` on `W` and `ρΛ` on `Λ`, acting diagonally via `Sym²(ρW g)` and
`ρW g ⊗ ρΛ g`. -/
noncomputable def toroidalBaseRepresentation (ρW : Representation R G W)
    (ρΛ : Representation R G Λ) :
    Representation R G (homogeneousSubmodule R W 2 × (W ⊗[R] Λ)) where
  toFun g :=
    LinearMap.prodMap (homogeneousSubmoduleMapₛₗ (ρW g) 2) (TensorProduct.map (ρW g) (ρΛ g))
  map_one' := by
    rw [ρW.map_one, ρΛ.map_one, Module.End.one_eq_id, Module.End.one_eq_id,
      homogeneousSubmoduleMapₛₗ_id, TensorProduct.map_id]
    ext x <;> rfl
  map_mul' g h := by
    rw [ρW.map_mul, ρΛ.map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      homogeneousSubmoduleMapₛₗ_comp, Module.End.mul_eq_comp,
      show TensorProduct.map (ρW g ∘ₗ ρW h) (ρΛ g ∘ₗ ρΛ h) =
        (TensorProduct.map (ρW g) (ρΛ g)).comp (TensorProduct.map (ρW h) (ρΛ h)) from
        TensorProduct.ext' fun _ _ ↦ rfl]
    ext x <;> rfl

/-- Definitional unfolding of `toroidalBaseRepresentation` as a product linear map. -/
theorem toroidalBaseRepresentation_def (ρW : Representation R G W)
    (ρΛ : Representation R G Λ) (g : G) :
    toroidalBaseRepresentation ρW ρΛ g =
      LinearMap.prodMap (homogeneousSubmoduleMapₛₗ (ρW g) 2) (TensorProduct.map (ρW g) (ρΛ g)) :=
  (rfl)

@[simp, grind =]
theorem toroidalBaseRepresentation_apply (ρW : Representation R G W)
    (ρΛ : Representation R G Λ) (g : G)
    (x : homogeneousSubmodule R W 2 × (W ⊗[R] Λ)) :
    toroidalBaseRepresentation ρW ρΛ g x =
      (homogeneousSubmoduleMapₛₗ (ρW g) 2 x.1, TensorProduct.map (ρW g) (ρΛ g) x.2) :=
  (rfl)

end ToroidalBase

/-- Over an integral domain `R`, `g : G` lies in the kernel of `toroidalBaseRepresentation ρW ρΛ`
(with `W` free and nontrivial) iff `(ρW g, ρΛ g)` is `(id, id)` or `(-id, -id)`. -/
theorem mem_ker_toroidalBaseRepresentation_iff {R G W Λ : Type*} [CommRing R] [IsDomain R]
    [Group G] [AddCommGroup W] [Module R W] [Module.Free R W] [Nontrivial W]
    [AddCommGroup Λ] [Module R Λ] (ρW : Representation R G W) (ρΛ : Representation R G Λ)
    {g : G} :
    g ∈ (toroidalBaseRepresentation ρW ρΛ).ker ↔
      (ρW g = LinearMap.id ∧ ρΛ g = LinearMap.id) ∨
        (ρW g = -LinearMap.id ∧ ρΛ g = -LinearMap.id) := by
  rw [MonoidHom.mem_ker, Module.End.one_eq_id, ← homogeneousSubmoduleMapₛₗ_two_and_tensor_eq_id_iff]
  refine ⟨fun h ↦ ⟨LinearMap.ext fun x ↦ congrArg Prod.fst (LinearMap.congr_fun h (x, 0)),
    LinearMap.ext fun y ↦ congrArg Prod.snd (LinearMap.congr_fun h (0, y))⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [toroidalBaseRepresentation_def, h1, h2]; ext x <;> rfl

/-- Dimension formula for the toroidal base space `Sym²_K W × (W ⊗_K Λ)` over a field `K`. -/
theorem finrank_toroidalBaseSpace {K W Λ : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup Λ] [Module K Λ] [FiniteDimensional K Λ] :
    Module.finrank K (homogeneousSubmodule K W 2 × (W ⊗[K] Λ)) =
      (Module.finrank K W + 1).choose 2 + Module.finrank K W * Module.finrank K Λ := by
  rw [Module.finrank_prod, finrank_homogeneousSubmodule_two, Module.finrank_tensorProduct]

/-- Positive and negative kernel witness for `toroidalBaseRepresentation` on `ℤˣ × ℤˣ` acting by
independent signs on `W = ℚ` and `Λ = Fin 2 → ℚ` (`dim = 3`). -/
theorem toroidalBaseRepresentation_witness_rat :
    ∃ (ρW : Representation ℚ (ℤˣ × ℤˣ) ℚ) (ρΛ : Representation ℚ (ℤˣ × ℤˣ) (Fin 2 → ℚ)),
      ((-1, -1) : ℤˣ × ℤˣ) ∈ (toroidalBaseRepresentation ρW ρΛ).ker ∧
      ((1, -1) : ℤˣ × ℤˣ) ∉ (toroidalBaseRepresentation ρW ρΛ).ker ∧
      ((-1, 1) : ℤˣ × ℤˣ) ∉ (toroidalBaseRepresentation ρW ρΛ).ker ∧
      Module.finrank ℚ (homogeneousSubmodule ℚ ℚ 2 × (ℚ ⊗[ℚ] (Fin 2 → ℚ))) = 3 := by
  let ρW : Representation ℚ (ℤˣ × ℤˣ) ℚ :=
    ⟨⟨fun g ↦ (g.1 : ℤ) • LinearMap.id, by ext; simp⟩, fun _ _ ↦ by ext; simp [mul_smul]⟩
  let ρΛ : Representation ℚ (ℤˣ × ℤˣ) (Fin 2 → ℚ) :=
    ⟨⟨fun g ↦ (g.2 : ℤ) • LinearMap.id, by ext; simp⟩, fun _ _ ↦ by ext; simp [mul_smul]⟩
  have hid_ne : (-LinearMap.id : ℚ →ₗ[ℚ] ℚ) ≠ LinearMap.id := fun h ↦
    absurd (LinearMap.congr_fun h 1) (by norm_num)
  have hΛ_ne : (-LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ≠ LinearMap.id := fun h ↦
    absurd (congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0) (by norm_num)
  refine ⟨ρW, ρΛ, (mem_ker_toroidalBaseRepresentation_iff ρW ρΛ).mpr
    (Or.inr ⟨by ext; simp [ρW], by ext; simp [ρΛ]⟩), ?_, ?_, ?_⟩
  · rw [mem_ker_toroidalBaseRepresentation_iff]
    rintro (⟨_, hΛ⟩ | ⟨hW, _⟩)
    · exact hΛ_ne (by simpa [ρΛ] using hΛ)
    · exact hid_ne.symm (by simpa [ρW] using hW)
  · rw [mem_ker_toroidalBaseRepresentation_iff]
    rintro (⟨hW, _⟩ | ⟨_, hΛ⟩)
    · exact hid_ne (by simpa [ρW] using hW)
    · exact hΛ_ne.symm (by simpa [ρΛ] using hΛ)
  · rw [finrank_toroidalBaseSpace, Module.finrank_self, Module.finrank_fin_fun]; decide

end Representation
