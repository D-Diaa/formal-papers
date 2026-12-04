/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.RepresentationBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# Gowers Quasirandom Groups, Convolution Mixing, and Special Linear Bounds

A finite group $G$ is *quasirandom* in the sense of Gowers (2008) when every nontrivial
finite-dimensional complex representation of $G$ has large dimension $d$. Diagonalizing the
positive self-adjoint Gram operator $M = T_X^* T_X$ of left convolution by $X \subseteq G$ on the
zero-sum hyperplane $V_0 \le \ell^2(G)$ and exploiting $G$-equivariance under the fixed-point-free
right-regular representation forces the top eigenspace of $M$ to have dimension at least $d$.
Combining this multiplicity lower bound with Bessel's inequality yields Gowers's spectral
convolution estimate $d \, \lVert T_X u \rVert^2 \le \lvert G \rvert \, \lvert X \rvert \,
\lVert u \rVert^2$ on $V_0$, the Babai–Nikolov–Pyber bipartite mixing inequality, and Gowers's
triple-product theorem $A B C = G$ whenever $\lvert G \rvert^3 < d \, \lvert A \rvert \,
\lvert B \rvert \, \lvert C \rvert$.

Over an arbitrary finite field $k$ (including characteristic $2$, where the Frobenius squaring map
$t \mapsto t^2$ on $k^\times$ is bijective and yields the stronger bound $\lvert k \rvert - 1$),
we establish the unconditional Jordan–Schur lower bound $\lfloor (\lvert k \rvert - 1) / 2 \rfloor$
on nontrivial representations of $\mathrm{SL}(2, k)$, deduce triple-product covering in
$\mathrm{SL}(2, k)$ across all characteristics, and prove benchmark separation between finite
commutative groups and $\mathrm{SL}(2, \mathbb{Z}/5\mathbb{Z})$.

## Main declarations

* `PaperLib.Group.HasMinRepDim`: predicate asserting that every nontrivial finite-dimensional
  complex representation of `G` has dimension at least `d`.
* `PaperLib.Group.HasMinRepDim.le_finrank`: universe-polymorphic elimination of
  `PaperLib.Group.HasMinRepDim` for arbitrary finite-dimensional `ℂ`-representations `(V : Type*)`.
* `PaperLib.MulEquiv.hasMinRepDim_iff`: invariance of `PaperLib.Group.HasMinRepDim` under group
  isomorphism.
* `PaperLib.Group.zeroSumSubspace`, `PaperLib.Group.leftConv`: the zero-sum hyperplane in
  `EuclideanSpace ℂ G` and the left-convolution operator `(T_X f) g = ∑ x ∈ X, f (x⁻¹ * g)`.
* `PaperLib.Group.HasMinRepDim.mul_norm_leftConv_sq_le`: Gowers's spectral convolution bound
  `d * ‖leftConv X u‖ ^ 2 ≤ Fintype.card G * X.card * ‖u‖ ^ 2` for `u ∈ zeroSumSubspace G`.
* `PaperLib.Group.HasMinRepDim.sq_card_mul_mem_sub_le`: the Babai–Nikolov–Pyber mixing inequality
  for `{(x, y) ∈ X ×ˢ Y | x * y ∈ Z}`.
* `PaperLib.Group.HasMinRepDim.mul_mul_eq_univ_finset`,
  `PaperLib.Group.HasMinRepDim.mul_mul_eq_univ`: Gowers's triple-product covering theorem
  `X * Y * Z = Finset.univ` and `A * B * C = Set.univ`.
* `PaperLib.Matrix.SpecialLinearGroup.finrank_ge_sub_one_of_charTwo`: characteristic-`2`
  Jordan–Schur bound `Fintype.card k - 1 ≤ Module.finrank E V` for `SL(2, k)`.
* `PaperLib.Matrix.SpecialLinearGroup.finrank_ge_half_of_nontrivial_representation`,
  `PaperLib.Matrix.SpecialLinearGroup.hasMinRepDim_half`,
  `PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_ncard_gt`,
  `PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_natCard_lt`: unconditional
  all-characteristic Jordan–Schur lower bound and triple-product covering theorem for `SL(2, k)`.
* `PaperLib.Group.not_hasMinRepDim_two_of_commGroup`,
  `PaperLib.Group.hasMinRepDim_sl2_zmod_five`: abelian obstruction at `d = 2` and positive
  benchmark on `SL(2, ZMod 5)`.
-/

public section

open scoped MatrixGroups Pointwise ComplexConjugate

namespace PaperLib

/-! ### Shared private algebraic helpers for commuting representations -/

section CommutingEigencharacters

private lemma linearIndependent_of_distinct_characters {k E V : Type*}
    [Field E] [AddCommGroup V] [Module E V]
    (u : k → V →ₗ[E] V) {ι : Type*} (v : ι → V) (χ : ι → k → E)
    (hv : ∀ i, v i ≠ 0)
    (heig : ∀ i x, u x (v i) = χ i x • v i)
    (hinj : Function.Injective χ) :
    LinearIndependent E v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i his
    by_cases hcard : s.card ≤ 1
    · have hs_eq : s = {i} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨his, fun j hj ↦ ?_⟩
        by_contra hji
        have h2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨i, his, j, hj, fun h ↦ hji h.symm⟩
        omega
      rw [hs_eq, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv i)
    · obtain ⟨j, hjs, hji⟩ : ∃ j ∈ s, j ≠ i := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        exact if hai : a = i then ⟨b, hb, fun h ↦ hab (hai.trans h.symm)⟩ else ⟨a, ha, hai⟩
      obtain ⟨x, hx⟩ : ∃ x, χ i x ≠ χ j x := by
        by_contra! h; exact hji (hinj (funext h)).symm
      let s' : Finset ι := s.erase j
      have hss' : s' ⊂ s := Finset.erase_ssubset hjs
      have hsum' : ∑ l ∈ s', (c l * (χ l x - χ j x)) • v l = 0 := by
        have happly : u x (∑ l ∈ s, c l • v l) - χ j x • (∑ l ∈ s, c l • v l) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at happly
        have hterm : ∑ l ∈ s, (u x (c l • v l) - χ j x • (c l • v l)) =
            ∑ l ∈ s, (c l * (χ l x - χ j x)) • v l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, heig l x, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        rw [hterm, ← Finset.add_sum_erase _ _ hjs] at happly
        simpa [s'] using happly
      have his' : i ∈ s' := Finset.mem_erase.mpr ⟨hji.symm, his⟩
      have hmul0 : c i * (χ i x - χ j x) = 0 :=
        ih s' hss' (fun l ↦ c l * (χ l x - χ j x)) hsum' i his'
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hx)

private lemma exists_common_eigenvector_of_commGroup {A E V : Type*}
    [CommGroup A] [Finite A] [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E A V) {a₀ : A} (ha₀ : ρ a₀ ≠ LinearMap.id) :
    ∃ (v₀ : V) (χ : A →* E), v₀ ≠ 0 ∧ χ a₀ ≠ 1 ∧
      ∀ a : A, ρ a v₀ = χ a • v₀ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let m : ℕ := Fintype.card A
  have hm_ne : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let T₀ : V →ₗ[E] V := ρ a₀ - LinearMap.id
  let W : Submodule E V := LinearMap.range T₀
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot; apply ha₀; ext v
    have hv : T₀ v ∈ W := LinearMap.mem_range_self T₀ v
    rw [hbot, Submodule.mem_bot] at hv
    exact sub_eq_zero.mp hv
  have hW_inv : ∀ a : A, ∀ w ∈ W, ρ a w ∈ W := by
    rintro a _ ⟨v, rfl⟩
    refine ⟨ρ a v, ?_⟩
    have hcomm : ρ a ∘ₗ ρ a₀ = ρ a₀ ∘ₗ ρ a := by
      change ρ a * ρ a₀ = ρ a₀ * ρ a
      rw [← map_mul, ← map_mul, mul_comm]
    have h1 := LinearMap.congr_fun hcomm v
    simp only [LinearMap.comp_apply] at h1
    simp only [T₀, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h1]
  have hW_no_fix : ∀ w ∈ W, ρ a₀ w = w → w = 0 := by
    rintro _ ⟨v, rfl⟩ hfix
    have hpow_fix : ∀ j : ℕ, (ρ a₀ ^ j) (T₀ v) = T₀ v := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    have hsum_eq : (m : E) • T₀ v = ∑ j ∈ Finset.range m, (ρ a₀ ^ j) (T₀ v) := by
      simp [hpow_fix, Nat.cast_smul_eq_nsmul]
    have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (ρ a₀ ^ j) (T₀ v) =
        (ρ a₀ ^ k) v - v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hterm : (ρ a₀ ^ k) (T₀ v) = (ρ a₀ ^ (k + 1)) v - (ρ a₀ ^ k) v := by
          simp only [T₀, LinearMap.sub_apply, LinearMap.id_apply, map_sub, pow_succ,
            mul_apply_eq_comp]
        rw [hterm]; abel
    have hpow1 : (ρ a₀ ^ m) v = v := by
      rw [← map_pow, pow_card_eq_one, map_one]; rfl
    have hzero : (m : E) • T₀ v = 0 := by rw [hsum_eq, htele m, hpow1, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left hm_ne
  let P : ℕ → Prop := fun d ↦ ∃ U : Submodule E V, U ≤ W ∧ U ≠ ⊥ ∧
    (∀ a : A, ∀ w ∈ U, ρ a w ∈ U) ∧ Module.finrank E U = d
  have hP_ex : ∃ d, P d := ⟨Module.finrank E W, W, le_rfl, hW_ne_bot, hW_inv, rfl⟩
  let d₀ := Nat.find hP_ex
  obtain ⟨W₀, hW₀_le, hW₀_ne, hW₀_inv, hW₀_dim⟩ := Nat.find_spec hP_ex
  have hW₀_min : ∀ U : Submodule E V, U ≤ W₀ → U ≠ ⊥ →
      (∀ a : A, ∀ w ∈ U, ρ a w ∈ U) → U = W₀ := by
    intro U hU_le hU_ne hU_inv
    have hdim_le : Module.finrank E U ≤ Module.finrank E W₀ := Submodule.finrank_mono hU_le
    have hdim_ge : d₀ ≤ Module.finrank E U :=
      Nat.find_min' hP_ex ⟨U, hU_le.trans hW₀_le, hU_ne, hU_inv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hU_le (le_antisymm hdim_le (hW₀_dim ▸ hdim_ge))
  have _ : Nontrivial W₀ := Submodule.nontrivial_iff_ne_bot.mpr hW₀_ne
  have hex_eig : ∀ a : A, ∃ c : E, ∀ w ∈ W₀, ρ a w = c • w := by
    intro a
    let f_a : Module.End E W₀ := (ρ a).restrict (hW₀_inv a)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f_a
    let E_c : Submodule E V := (Module.End.eigenspace f_a c).map W₀.subtype
    have hEc_le : E_c ≤ W₀ := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hEc_ne : E_c ≠ ⊥ := by
      intro hbot; apply Module.End.hasEigenvalue_iff.mp hc; ext w
      refine ⟨fun hw ↦ Subtype.ext ?_, fun hw ↦ ?_⟩
      · have hmem : (w : V) ∈ E_c := ⟨w, hw, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      · rw [Submodule.mem_bot] at hw; subst hw; exact Submodule.zero_mem _
    have hEc_inv : ∀ b : A, ∀ w ∈ E_c, ρ b w ∈ E_c := by
      rintro b _ ⟨w, hw, rfl⟩
      refine ⟨⟨ρ b w.1, hW₀_inv b w.1 w.2⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]; apply Subtype.ext
      have hcomm : ρ a (ρ b w.1) = ρ b (ρ a w.1) := by
        change (ρ a * ρ b) w.1 = (ρ b * ρ a) w.1; rw [← map_mul, ← map_mul, mul_comm]
      have hw' : ρ a w.1 = c • w.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
      change ρ a (ρ b w.1) = c • ρ b w.1; rw [hcomm, hw', map_smul]
    have hEc_eq : E_c = W₀ := hW₀_min E_c hEc_le hEc_ne hEc_inv
    refine ⟨c, fun w hw ↦ ?_⟩
    obtain ⟨w', hw', rfl⟩ := hEc_eq ▸ hw
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw')
  choose c hc using hex_eig
  obtain ⟨v₀, hv₀W, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀_ne
  have hc_one : c 1 = 1 := by
    have h1 : c 1 • v₀ = (1 : E) • v₀ := by rw [← hc 1 v₀ hv₀W, map_one, one_smul]; rfl
    exact smul_left_injective E hv₀_ne h1
  have hc_mul : ∀ a b : A, c (a * b) = c a * c b := fun a b ↦ by
    have h1 : c (a * b) • v₀ = (c a * c b) • v₀ := by
      calc c (a * b) • v₀ = ρ a (ρ b v₀) := by rw [← hc (a * b) v₀ hv₀W, map_mul]; rfl
        _ = (c a * c b) • v₀ := by
            rw [hc b v₀ hv₀W, map_smul, hc a v₀ hv₀W, smul_smul, mul_comm]
    exact smul_left_injective E hv₀_ne h1
  refine ⟨v₀, ⟨⟨c, hc_one⟩, hc_mul⟩, hv₀_ne, fun h1 ↦ hv₀_ne ?_, fun a ↦ hc a v₀ hv₀W⟩
  exact hW_no_fix v₀ (hW₀_le hv₀W) (by rw [hc a₀ v₀ hv₀W, show c a₀ = 1 from h1, one_smul])

end CommutingEigencharacters

/-! ### 1. Minimum nontrivial complex representation dimension -/

namespace Group

/-- A group `G` satisfies `Group.HasMinRepDim G d` when every finite-dimensional complex
representation `(V, ρ)` of `G` that is nontrivial (`∃ g : G, ρ g ≠ LinearMap.id`) has complex
dimension `d ≤ Module.finrank ℂ V`. -/
def HasMinRepDim (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), (∃ g : G, ρ g ≠ LinearMap.id) → d ≤ Module.finrank ℂ V

/-- Definitional unfolding of `PaperLib.Group.HasMinRepDim`. -/
theorem hasMinRepDim_def (G : Type*) [Group G] (d : ℕ) :
    HasMinRepDim G d ↔
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), (∃ g : G, ρ g ≠ LinearMap.id) → d ≤ Module.finrank ℂ V := by
  rfl

/-- Equivalence unfolding of `PaperLib.Group.HasMinRepDim`. -/
@[grind =]
theorem hasMinRepDim_iff {G : Type*} [Group G] {d : ℕ} :
    HasMinRepDim G d ↔
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), (∃ g : G, ρ g ≠ LinearMap.id) → d ≤ Module.finrank ℂ V := by
  rfl

/-- Downward monotonicity of `PaperLib.Group.HasMinRepDim` in the dimension bound `d`. -/
theorem HasMinRepDim.mono {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (hd : HasMinRepDim G d₂) :
    HasMinRepDim G d₁ :=
  fun V _ _ _ ρ hnt ↦ hle.trans (hd V ρ hnt)

/-- Every group satisfies `Group.HasMinRepDim G 0`. -/
@[simp]
theorem hasMinRepDim_zero (G : Type*) [Group G] : HasMinRepDim G 0 :=
  fun _ _ _ _ _ _ ↦ Nat.zero_le _

/-- Every group satisfies `Group.HasMinRepDim G 1`, because any vector space admitting a
non-identity linear map is nontrivial and hence has positive `ℂ`-dimension. -/
theorem hasMinRepDim_one (G : Type*) [Group G] : HasMinRepDim G 1 := by
  intro V _ _ _ ρ ⟨g, hg⟩
  have hne : ∃ v : V, ρ g v ≠ v := by
    by_contra! hall
    exact hg (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hne
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by rw [h0, map_zero])
  have : Nontrivial V := ⟨⟨v, 0, hv0⟩⟩
  exact Module.finrank_pos

/-- Universe-polymorphic elimination of `PaperLib.Group.HasMinRepDim`: transporting `ρ` across a
basis coordinate equivalence `V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)` yields
`d ≤ Module.finrank ℂ V` for finite-dimensional `ℂ`-representations in any universe. -/
theorem HasMinRepDim.le_finrank {G : Type*} [Group G] {d : ℕ} (hd : HasMinRepDim G d)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    d ≤ Module.finrank ℂ V := by
  let n : ℕ := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ G (Fin n → ℂ) :=
    { toFun := fun g ↦ e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by
        ext x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mul_apply_eq_comp, map_mul,
          e.symm_apply_apply] }
  obtain ⟨g, hg⟩ := hnt
  have hg' : ρ' g ≠ LinearMap.id := by
    intro hEq; apply hg; ext v
    have hv := LinearMap.congr_fun hEq (e v)
    simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply, LinearMap.id_apply] at hv
    exact e.injective hv
  have hle := hd (Fin n → ℂ) ρ' ⟨g, hg'⟩
  rwa [Module.finrank_fin_fun] at hle

end Group

/-- Group isomorphisms preserve `PaperLib.Group.HasMinRepDim`. -/
theorem MulEquiv.hasMinRepDim_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} :
    Group.HasMinRepDim G d ↔ Group.HasMinRepDim H d := by
  constructor
  · intro hG V _ _ _ ρ ⟨b, hb⟩
    refine hG V (ρ.comp e.toMonoidHom) ⟨e.symm b, ?_⟩
    simpa [MonoidHom.comp_apply] using hb
  · intro hH V _ _ _ ρ ⟨a, ha⟩
    refine hH V (ρ.comp e.symm.toMonoidHom) ⟨e a, ?_⟩
    simpa [MonoidHom.comp_apply] using ha

namespace Group

/-! ### 2. Gowers convolution operator bound and triple-product theorem -/

section ConvolutionAndTripleProduct

/-- The zero-sum `ℂ`-subspace `{f : EuclideanSpace ℂ G | ∑ g : G, f g = 0}` inside
`EuclideanSpace ℂ G`. -/
noncomputable def zeroSumSubspace (G : Type*) [Fintype G] :
    Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f : EuclideanSpace ℂ G | ∑ g : G, f g = 0}
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    simp [Finset.sum_add_distrib, hu, hv]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    simp [← Finset.mul_sum, hu]

/-- Definitional unfolding of `PaperLib.Group.zeroSumSubspace`. -/
theorem zeroSumSubspace_def (G : Type*) [Fintype G] :
    (zeroSumSubspace G : Set (EuclideanSpace ℂ G)) =
      {f : EuclideanSpace ℂ G | ∑ g : G, f g = 0} := by
  rfl

@[simp, grind =]
theorem mem_zeroSumSubspace_iff {G : Type*} [Fintype G] {f : EuclideanSpace ℂ G} :
    f ∈ zeroSumSubspace G ↔ ∑ g : G, f g = 0 := by
  rfl

/-- The left-convolution linear operator `T_X : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G`
associated to a finite subset `X : Finset G`, given by `(leftConv X f) g = ∑ x ∈ X, f (x⁻¹ * g)`. -/
noncomputable def leftConv {G : Type*} [Group G] (X : Finset G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun g ↦ ∑ x ∈ X, f (x⁻¹ * g)
  map_add' u v := by ext g; simp [Finset.sum_add_distrib]
  map_smul' c u := by ext g; simp [Finset.mul_sum]

/-- Definitional unfolding of `PaperLib.Group.leftConv`. -/
theorem leftConv_def {G : Type*} [Group G] (X : Finset G)
    (f : EuclideanSpace ℂ G) :
    leftConv X f = WithLp.toLp 2 fun g ↦ ∑ x ∈ X, f (x⁻¹ * g) := by
  rfl

@[simp, grind =]
theorem leftConv_apply {G : Type*} [Group G] (X : Finset G)
    (f : EuclideanSpace ℂ G) (g : G) :
    leftConv X f g = ∑ x ∈ X, f (x⁻¹ * g) := by
  rfl

/-- Left convolution `Group.leftConv X` preserves `Group.zeroSumSubspace G`. -/
theorem leftConv_mem_zeroSumSubspace {G : Type*} [Group G] [Fintype G]
    (X : Finset G) {f : EuclideanSpace ℂ G} (hf : f ∈ zeroSumSubspace G) :
    leftConv X f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace_iff] at hf ⊢
  calc ∑ g : G, leftConv X f g
      = ∑ x ∈ X, ∑ g : G, f (x⁻¹ * g) := Finset.sum_comm
    _ = ∑ x ∈ X, ∑ g : G, f g :=
        Finset.sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun _ ↦ rfl
    _ = 0 := by simp [hf]

private noncomputable def rightRegFull {G : Type*} [Group G] (h : G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 fun g ↦ f (g * h)
  map_add' u v := by ext g; simp
  map_smul' c u := by ext g; simp

private lemma rightRegFull_mem_zeroSumSubspace {G : Type*} [Group G] [Fintype G]
    (h : G) {f : EuclideanSpace ℂ G} (hf : f ∈ zeroSumSubspace G) :
    rightRegFull h f ∈ zeroSumSubspace G := by
  rw [mem_zeroSumSubspace_iff] at hf ⊢
  exact (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl).trans hf

private noncomputable def rightRegZeroSum (G : Type*) [Group G] [Fintype G] :
    Representation ℂ G (zeroSumSubspace G) where
  toFun h := (rightRegFull h).restrict fun _ hf ↦ rightRegFull_mem_zeroSumSubspace h hf
  map_one' := by ext ⟨f, hf⟩ g; simp [rightRegFull]
  map_mul' h₁ h₂ := by ext ⟨f, hf⟩ g; simp [rightRegFull, mul_assoc]

private lemma inner_rightRegZeroSum_eq {G : Type*} [Group G] [Fintype G]
    (h : G) (u v : zeroSumSubspace G) :
    inner ℂ (rightRegZeroSum G h u) (rightRegZeroSum G h v) = inner ℂ u v :=
  Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl

private lemma rightRegZeroSum_fixed_eq_zero {G : Type*} [Group G] [Fintype G]
    {u : zeroSumSubspace G} (hfix : ∀ h : G, rightRegZeroSum G h u = u) :
    u = 0 := by
  have hconst : ∀ h : G, u.1 h = u.1 1 := fun h ↦ by
    have h1 := congrArg (fun w : zeroSumSubspace G ↦ w.1 1) (hfix h)
    change u.1 (1 * h) = u.1 1 at h1
    rwa [one_mul] at h1
  have hu0 : (Fintype.card G : ℂ) * u.1 1 = 0 := by
    calc (Fintype.card G : ℂ) * u.1 1
        = ∑ _g : G, u.1 1 := by simp
      _ = ∑ g : G, u.1 g := Finset.sum_congr rfl fun g _ ↦ (hconst g).symm
      _ = 0 := u.2
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1_zero : u.1 1 = 0 := (mul_eq_zero.mp hu0).resolve_left hcard_ne
  ext g
  exact (hconst g).trans h1_zero

private lemma sum_norm_sq_leftConv_orthonormal_le {G : Type*} [Group G] [Fintype G]
    {n : ℕ} {v : Fin n → EuclideanSpace ℂ G} (hv : Orthonormal ℂ v) (X : Finset G) :
    ∑ i : Fin n, ‖leftConv X (v i)‖ ^ 2 ≤ (Fintype.card G : ℝ) * X.card := by
  classical
  have hbessel_at : ∀ g : G, ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2 ≤ (X.card : ℝ) := by
    intro g
    let e_g : G ≃ G :=
      { toFun := fun x ↦ x⁻¹ * g
        invFun := fun y ↦ g * y⁻¹
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp }
    let w_g : EuclideanSpace ℂ G :=
      WithLp.toLp 2 fun y : G ↦ if g * y⁻¹ ∈ X then (1 : ℂ) else 0
    have hinner_eq : ∀ i : Fin n, ‖leftConv X (v i) g‖ = ‖inner ℂ (v i) w_g‖ := by
      intro i
      have hval : inner ℂ (v i) w_g = conj (leftConv X (v i) g) := by
        rw [PiLp.inner_apply]
        calc ∑ y : G, inner ℂ (v i y) (w_g y)
            = ∑ x : G, inner ℂ (v i (e_g x)) (w_g (e_g x)) :=
                (Fintype.sum_equiv e_g _ _ fun _ ↦ rfl).symm
          _ = ∑ x : G, conj (v i (x⁻¹ * g)) * (if x ∈ X then (1 : ℂ) else 0) :=
                Finset.sum_congr rfl fun x _ ↦ by simp [w_g, e_g, mul_comm]
          _ = ∑ x ∈ X, conj (v i (x⁻¹ * g)) := by simp
          _ = conj (leftConv X (v i) g) := by simp [leftConv_apply, map_sum]
      rw [hval, RCLike.norm_conj]
    have hwg_norm : ‖w_g‖ ^ 2 = (X.card : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ y : G, ‖w_g y‖ ^ 2
          = ∑ x : G, ‖w_g (e_g x)‖ ^ 2 := (Fintype.sum_equiv e_g _ _ fun _ ↦ rfl).symm
        _ = ∑ x : G, (if x ∈ X then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ X <;> simp [w_g, e_g, hx]
        _ = (X.card : ℝ) := by simp
    calc ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2
        = ∑ i : Fin n, ‖inner ℂ (v i) w_g‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hinner_eq i]
      _ ≤ ‖w_g‖ ^ 2 := hv.sum_inner_products_le w_g
      _ = (X.card : ℝ) := hwg_norm
  calc ∑ i : Fin n, ‖leftConv X (v i)‖ ^ 2
      = ∑ i : Fin n, ∑ g : G, ‖leftConv X (v i) g‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ g : G, ∑ i : Fin n, ‖leftConv X (v i) g‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _g : G, (X.card : ℝ) := Finset.sum_le_sum fun g _ ↦ hbessel_at g
    _ = (Fintype.card G : ℝ) * X.card := by simp

/-- **Gowers's spectral convolution bound on the zero-sum subspace.** If a finite group `G`
satisfies `Group.HasMinRepDim G d`, then for any subset `X : Finset G` and any zero-sum vector
`u ∈ Group.zeroSumSubspace G`,
`(d : ℝ) * ‖leftConv X u‖ ^ 2 ≤ Fintype.card G * X.card * ‖u‖ ^ 2`. -/
theorem HasMinRepDim.mul_norm_leftConv_sq_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : HasMinRepDim G d) (X : Finset G) {u : EuclideanSpace ℂ G}
    (hu : u ∈ zeroSumSubspace G) :
    (d : ℝ) * ‖leftConv X u‖ ^ 2 ≤ (Fintype.card G : ℝ) * X.card * ‖u‖ ^ 2 := by
  classical
  let V₀ := zeroSumSubspace G
  let u₀ : V₀ := ⟨u, hu⟩
  by_cases hsub : Subsingleton V₀
  · have hu_eq : u = 0 := congrArg Subtype.val (Subsingleton.elim u₀ 0)
    simp [hu_eq]
  · have _ : Nontrivial V₀ := not_subsingleton_iff_nontrivial.mp hsub
    let T_X : V₀ →ₗ[ℂ] V₀ := (leftConv X).restrict fun _ hf ↦ leftConv_mem_zeroSumSubspace X hf
    let M : V₀ →ₗ[ℂ] V₀ := LinearMap.adjoint T_X ∘ₗ T_X
    have hM_symm : M.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T_X
    have hM_inner : ∀ w : V₀, inner ℂ w (M w) = ((‖T_X w‖ : ℂ) ^ 2) := fun w ↦
      (LinearMap.adjoint_inner_right T_X w (T_X w)).trans (inner_self_eq_norm_sq_to_K (T_X w))
    have hM_nonneg : ∀ w : V₀, 0 ≤ RCLike.re (inner ℂ w (M w)) := fun w ↦ by
      rw [hM_inner w]; norm_cast; exact sq_nonneg _
    let R := rightRegZeroSum G
    have hTR_comm : ∀ (h : G) (w : V₀), T_X (R h w) = R h (T_X w) := fun h w ↦ by
      ext g
      change ∑ x ∈ X, w.1 ((x⁻¹ * g) * h) = ∑ x ∈ X, w.1 (x⁻¹ * (g * h))
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_assoc]
    have hR_inv_apply : ∀ (k : G) (y : V₀), R k⁻¹ (R k y) = y := fun k y ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hR_apply_inv : ∀ (k : G) (y : V₀), R k (R k⁻¹ y) = y := fun k y ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have hAdjR_comm : ∀ (h : G) (w : V₀),
        LinearMap.adjoint T_X (R h w) = R h (LinearMap.adjoint T_X w) := by
      intro h w
      refine ext_inner_left ℂ fun z ↦ ?_
      have hunit1 : inner ℂ (T_X z) (R h w) = inner ℂ (R h⁻¹ (T_X z)) w := by
        rw [← inner_rightRegZeroSum_eq h⁻¹ (T_X z) (R h w), hR_inv_apply]
      have hunit2 : inner ℂ (R h⁻¹ z) (LinearMap.adjoint T_X w) =
          inner ℂ z (R h (LinearMap.adjoint T_X w)) := by
        rw [← inner_rightRegZeroSum_eq h (R h⁻¹ z) (LinearMap.adjoint T_X w), hR_apply_inv]
      rw [LinearMap.adjoint_inner_right, hunit1, ← hTR_comm h⁻¹ z,
        ← LinearMap.adjoint_inner_right, hunit2]
    have hMR_comm : ∀ (h : G) (w : V₀), M (R h w) = R h (M w) := fun h w ↦ by
      change LinearMap.adjoint T_X (T_X (R h w)) = R h (LinearMap.adjoint T_X (T_X w))
      rw [hTR_comm, hAdjR_comm]
    let n : ℕ := Module.finrank ℂ V₀
    have hn_pos : 0 < n := Module.finrank_pos
    have hn : Module.finrank ℂ V₀ = n := rfl
    let i₀ : Fin n := ⟨0, hn_pos⟩
    let μ : Fin n → ℝ := hM_symm.eigenvalues hn
    let μ_max : ℝ := μ i₀
    let E_max : Submodule ℂ V₀ := Module.End.eigenspace M (μ_max : ℂ)
    have hE_inv : ∀ (h : G), ∀ w ∈ E_max, R h w ∈ E_max := fun h w hw ↦ by
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      rw [hMR_comm, hw, map_smul]
    let R_max : Representation ℂ G E_max :=
      { toFun := fun h ↦ (R h).restrict (hE_inv h)
        map_one' := by ext w; simp
        map_mul' := fun h₁ h₂ ↦ by ext w; simp }
    have hE_ne_bot : E_max ≠ ⊥ :=
      Module.End.hasEigenvalue_iff.mp (hM_symm.hasEigenvalue_eigenvalues hn i₀)
    obtain ⟨w₀, hw₀E, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_ne_bot
    have hR_max_nt : ∃ h : G, R_max h ≠ LinearMap.id := by
      by_contra! hall
      exact hw₀_ne (rightRegZeroSum_fixed_eq_zero fun h ↦
        congrArg Subtype.val (LinearMap.congr_fun (hall h) ⟨w₀, hw₀E⟩))
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (μ i : ℂ) = (μ_max : ℂ)
    have hd_le_S : d ≤ S.card :=
      (hM_symm.card_filter_eigenvalues_eq hn (μ_max : ℂ)).symm ▸ hd.le_finrank R_max hR_max_nt
    have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i ↦
      eigenvalue_nonneg_of_nonneg (hM_symm.hasEigenvalue_eigenvalues hn i) hM_nonneg
    have hμ_max_nonneg : 0 ≤ μ_max := hμ_nonneg i₀
    let b : OrthonormalBasis (Fin n) ℂ V₀ := hM_symm.eigenvectorBasis hn
    have hμ_eq_norm_sq : ∀ i : Fin n, μ i = ‖leftConv X (b i).1‖ ^ 2 := by
      intro i
      have h1 : inner ℂ (b i) (M (b i)) = (μ i : ℂ) := by
        rw [hM_symm.apply_eigenvectorBasis hn i, inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.1 i]
        norm_num
        rfl
      have h2 : inner ℂ (b i) (M (b i)) = ((‖leftConv X (b i).1‖ ^ 2 : ℝ) : ℂ) := by
        have hnorm_coe : ‖T_X (b i)‖ = ‖leftConv X (b i).1‖ := Submodule.norm_coe (T_X (b i))
        rw [hM_inner (b i), hnorm_coe]
        norm_cast
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have hd_μ_max_le : (d : ℝ) * μ_max ≤ (Fintype.card G : ℝ) * X.card := by
      calc (d : ℝ) * μ_max
          ≤ (S.card : ℝ) * μ_max := by gcongr
        _ = ∑ _i ∈ S, μ_max := by simp
        _ = ∑ i ∈ S, μ i := Finset.sum_congr rfl fun i hi ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Complex.ofReal_injective hi.symm
        _ ≤ ∑ i : Fin n, μ i := Finset.sum_le_univ_sum_of_nonneg hμ_nonneg
        _ = ∑ i : Fin n, ‖leftConv X (b i).1‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ hμ_eq_norm_sq i
        _ ≤ (Fintype.card G : ℝ) * X.card :=
            sum_norm_sq_leftConv_orthonormal_le (b.orthonormal.comp_linearIsometry V₀.subtypeₗᵢ) X
    let c : EuclideanSpace ℂ (Fin n) := b.repr u₀
    have hTu_norm_sq : ‖T_X u₀‖ ^ 2 ≤ μ_max * ‖u₀‖ ^ 2 := by
      have hre : ‖T_X u₀‖ ^ 2 = RCLike.re (inner ℂ u₀ (M u₀)) := by rw [hM_inner u₀]; norm_cast
      have hrepr : inner ℂ u₀ (M u₀) = inner ℂ (b.repr u₀) (b.repr (M u₀)) :=
        (b.repr.inner_map_map u₀ (M u₀)).symm
      have hexpand : RCLike.re (inner ℂ (b.repr u₀) (b.repr (M u₀))) =
          ∑ i : Fin n, μ i * ‖c i‖ ^ 2 := by
        rw [PiLp.inner_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hM_symm.eigenvectorBasis_apply_self_apply hn u₀ i]
        have hstep : RCLike.re (inner ℂ (c.ofLp i) ((μ i : ℂ) • c.ofLp i)) =
            μ i * ‖c.ofLp i‖ ^ 2 := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
            RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]; rfl
        exact hstep
      have hu_norm_sq : ‖u₀‖ ^ 2 = ∑ i : Fin n, ‖c i‖ ^ 2 := by
        rw [← b.repr.norm_map u₀, PiLp.norm_sq_eq_of_L2]
      rw [hre, hrepr, hexpand, hu_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_max : μ i ≤ μ_max := hM_symm.eigenvalues_antitone hn (Fin.le_def.mpr (Nat.zero_le _))
      gcongr
    have hnorm_Tu : ‖leftConv X u‖ = ‖T_X u₀‖ := Submodule.norm_coe (T_X u₀)
    calc (d : ℝ) * ‖leftConv X u‖ ^ 2
        = (d : ℝ) * ‖T_X u₀‖ ^ 2 := by rw [hnorm_Tu]
      _ ≤ (d : ℝ) * (μ_max * ‖u₀‖ ^ 2) := by gcongr
      _ = ((d : ℝ) * μ_max) * ‖u‖ ^ 2 := by rw [Submodule.norm_coe u₀]; ring
      _ ≤ ((Fintype.card G : ℝ) * X.card) * ‖u‖ ^ 2 := by gcongr

/-- **Babai–Nikolov–Pyber mixing inequality.** If a finite group `G` satisfies
`Group.HasMinRepDim G d`, then for any subsets `X Y Z : Finset G`, the deviation of the number of
pairs `(x, y) ∈ X ×ˢ Y` with `x * y ∈ Z` from `(X.card * Y.card * Z.card) / Fintype.card G`
satisfies
`((card {(x, y) ∈ X ×ˢ Y | x * y ∈ Z} - X.card * Y.card * Z.card / |G|) ^ 2) * d ≤
  |G| * X.card * Y.card * Z.card`. -/
theorem HasMinRepDim.sq_card_mul_mem_sub_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : HasMinRepDim G d) (X Y Z : Finset G) :
    ((((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℝ) -
      (X.card * Y.card * Z.card : ℝ) / Fintype.card G) ^ 2 * d ≤
      (Fintype.card G : ℝ) * X.card * Y.card * Z.card := by
  let ind : Finset G → EuclideanSpace ℂ G :=
    fun S ↦ WithLp.toLp 2 fun g ↦ if g ∈ S then (1 : ℂ) else 0
  let oneG : EuclideanSpace ℂ G := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hcardG_ne_C : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let bal : Finset G → EuclideanSpace ℂ G :=
    fun S ↦ ind S - ((S.card : ℂ) / Fintype.card G) • oneG
  have hinner_oneG : ∀ w : EuclideanSpace ℂ G,
      w ∈ zeroSumSubspace G → inner ℂ w oneG = 0 := by
    intro w hw
    rw [mem_zeroSumSubspace_iff] at hw
    rw [PiLp.inner_apply]
    have hsum : (∑ g : G, inner ℂ (w g) (oneG g)) = conj (∑ g : G, w g) := by
      simp [oneG, map_sum]
    rw [hsum, hw, map_zero]
  have hbal_mem : ∀ S : Finset G, bal S ∈ zeroSumSubspace G := by
    intro S
    rw [mem_zeroSumSubspace_iff]
    change ∑ g : G, (ind S g - ((S.card : ℂ) / Fintype.card G) * oneG g) = 0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ g : G, ind S g = (S.card : ℂ) := by simp [ind]
    have hs2 : ∑ g : G, oneG g = (Fintype.card G : ℂ) := by simp [oneG]
    rw [hs1, hs2, div_mul_cancel₀ _ hcardG_ne_C, sub_self]
  have hbal_norm_le : ∀ S : Finset G, ‖bal S‖ ^ 2 ≤ (S.card : ℝ) := by
    intro S
    let cS : ℂ := (S.card : ℂ) / Fintype.card G
    have hdecomp : ind S = bal S + cS • oneG := (sub_add_cancel _ _).symm
    have horth : inner ℂ (bal S) (cS • oneG) = 0 := by
      rw [inner_smul_right, hinner_oneG (bal S) (hbal_mem S), mul_zero]
    have hpyth : ‖ind S‖ ^ 2 = ‖bal S‖ ^ 2 + ‖cS • oneG‖ ^ 2 := by
      rw [hdecomp, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    have hind_sq : ‖ind S‖ ^ 2 = (S.card : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ g : G, ‖ind S g‖ ^ 2 = if g ∈ S then (1 : ℝ) else 0 := fun g ↦ by
        by_cases hg : g ∈ S <;> simp [ind, hg]
      simp [hterm]
    linarith [sq_nonneg ‖cS • oneG‖]
  let u := bal Y
  let v := bal Z
  have hu_mem : u ∈ zeroSumSubspace G := hbal_mem Y
  have hu_norm_le : ‖u‖ ^ 2 ≤ (Y.card : ℝ) := hbal_norm_le Y
  have hv_norm_le : ‖v‖ ^ 2 ≤ (Z.card : ℝ) := hbal_norm_le Z
  have hTu_mem : leftConv X u ∈ zeroSumSubspace G := leftConv_mem_zeroSumSubspace X hu_mem
  have hinner_one_Z : inner ℂ (leftConv X oneG) (ind Z) = (X.card : ℂ) * Z.card := by
    have hconv_one : leftConv X oneG = (X.card : ℂ) • oneG := by ext g; simp [leftConv_apply, oneG]
    rw [hconv_one, inner_smul_left, PiLp.inner_apply]
    simp [oneG, ind]
  have hcard_bij : ((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card =
      ((X ×ˢ Z).filter (fun p ↦ p.1⁻¹ * p.2 ∈ Y)).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.1 * p.2)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.1, hp.2⟩, by simp [hp.1.2]⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, hm⟩
      exact Prod.ext rfl (mul_left_cancel hm)
    · rintro ⟨x, g⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(x, x⁻¹ * g), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.1, hp.2⟩, by simpa using hp.1.2⟩
  have hinner_Y_Z : inner ℂ (leftConv X (ind Y)) (ind Z) =
      (((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℂ) := by
    rw [PiLp.inner_apply, hcard_bij]
    have h1 : (∑ g : G, inner ℂ (leftConv X (ind Y) g) (ind Z g)) =
        ∑ g ∈ Z, ∑ x ∈ X, (if x⁻¹ * g ∈ Y then (1 : ℂ) else 0) := by
      calc ∑ g : G, inner ℂ (leftConv X (ind Y) g) (ind Z g)
          = ∑ g : G, conj (leftConv X (ind Y) g) * (if g ∈ Z then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun g _ ↦ by simp [ind, mul_comm]
        _ = ∑ g ∈ Z, conj (leftConv X (ind Y) g) := by simp
        _ = ∑ g ∈ Z, ∑ x ∈ X, (if x⁻¹ * g ∈ Y then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun g _ ↦ by
                rw [leftConv_apply, map_sum]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                by_cases hxy : x⁻¹ * g ∈ Y <;> simp [ind, hxy]
    rw [h1, Finset.sum_comm, Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs <;> rfl
  let Δ : ℝ := (((X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ Z)).card : ℝ) -
    (X.card * Y.card * Z.card : ℝ) / Fintype.card G
  have hinner_uv : inner ℂ (leftConv X u) v = (Δ : ℂ) := by
    have h1 : inner ℂ (leftConv X u) v = inner ℂ (leftConv X u) (ind Z) := by
      simp only [v, bal, inner_sub_right, inner_smul_right, hinner_oneG _ hTu_mem, mul_zero,
        sub_zero]
    rw [h1]
    simp only [u, bal, map_sub, map_smul, inner_sub_left, inner_smul_left, hinner_Y_Z,
      hinner_one_Z]
    dsimp [Δ]
    push_cast
    rw [map_div₀, Complex.conj_natCast, Complex.conj_natCast]
    ring
  have hcs_sq : Δ ^ 2 ≤ ‖leftConv X u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hcs : |Δ| ≤ ‖leftConv X u‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real Δ, ← hinner_uv]
      exact norm_inner_le_norm (leftConv X u) v
    rw [← sq_abs Δ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg Δ) hcs 2
  have hspec := hd.mul_norm_leftConv_sq_le X hu_mem
  calc Δ ^ 2 * (d : ℝ)
      ≤ (‖leftConv X u‖ ^ 2 * ‖v‖ ^ 2) * (d : ℝ) := by gcongr
    _ = ((d : ℝ) * ‖leftConv X u‖ ^ 2) * ‖v‖ ^ 2 := by ring
    _ ≤ ((Fintype.card G : ℝ) * X.card * ‖u‖ ^ 2) * ‖v‖ ^ 2 := by gcongr
    _ ≤ ((Fintype.card G : ℝ) * X.card * Y.card) * Z.card := by gcongr
    _ = (Fintype.card G : ℝ) * X.card * Y.card * Z.card := by ring

/-- **Gowers's triple-product theorem (`Finset` version).** If a finite group `G` satisfies
`Group.HasMinRepDim G d` and `X Y Z : Finset G` satisfy
`(Fintype.card G : ℝ) ^ 3 < d * X.card * Y.card * Z.card`, then `X * Y * Z = Finset.univ`. -/
theorem HasMinRepDim.mul_mul_eq_univ_finset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : HasMinRepDim G d) {X Y Z : Finset G}
    (hcard : (Fintype.card G : ℝ) ^ 3 < (d : ℝ) * X.card * Y.card * Z.card) :
    X * Y * Z = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  by_contra hg₀
  let W : Finset G := Z.map ⟨fun z ↦ g₀ * z⁻¹, fun z₁ z₂ h ↦ inv_injective (mul_left_cancel h)⟩
  have hW_card : W.card = Z.card := Finset.card_map _
  have hempty : (X ×ˢ Y).filter (fun p ↦ p.1 * p.2 ∈ W) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun ⟨x, y⟩ hxy hmem ↦ hg₀ ?_
    simp only [Finset.mem_product] at hxy
    simp only [W, Finset.mem_map] at hmem
    obtain ⟨z, hz, hgz⟩ := hmem
    change g₀ * z⁻¹ = x * y at hgz
    have hg₀_eq : g₀ = x * y * z := by
      calc g₀ = (g₀ * z⁻¹) * z := by simp
        _ = x * y * z := by rw [hgz]
    rw [hg₀_eq]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul hxy.1 hxy.2) hz
  have hmix := hd.sq_card_mul_mem_sub_le X Y W
  rw [hempty, Finset.card_empty, Nat.cast_zero, hW_card] at hmix
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := hG_pos.ne'
  have hprod_pos : (0 : ℝ) < (X.card : ℝ) * Y.card * Z.card := by
    by_contra! hle
    have hprod_zero : (X.card : ℝ) * Y.card * Z.card = 0 := le_antisymm hle (by positivity)
    have hrhs_zero : (d : ℝ) * X.card * Y.card * Z.card = 0 := by
      calc (d : ℝ) * X.card * Y.card * Z.card
          = (d : ℝ) * ((X.card : ℝ) * Y.card * Z.card) := by ring
        _ = 0 := by rw [hprod_zero, mul_zero]
    linarith [pow_pos hG_pos 3]
  have hmul : (((X.card : ℝ) * Y.card * Z.card) * ((d : ℝ) * X.card * Y.card * Z.card)) ≤
      ((X.card : ℝ) * Y.card * Z.card) * (Fintype.card G : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hmix (sq_nonneg (Fintype.card G : ℝ))
    have h2 : ((0 : ℝ) - (X.card * Y.card * Z.card : ℝ) / Fintype.card G) ^ 2 * d *
        (Fintype.card G : ℝ) ^ 2 =
        ((X.card : ℝ) * Y.card * Z.card) * ((d : ℝ) * X.card * Y.card * Z.card) := by
      field_simp; ring
    have h3 : (Fintype.card G : ℝ) * X.card * Y.card * Z.card * (Fintype.card G : ℝ) ^ 2 =
        ((X.card : ℝ) * Y.card * Z.card) * (Fintype.card G : ℝ) ^ 3 := by ring
    linarith
  linarith [le_of_mul_le_mul_left hmul hprod_pos]

/-- **Gowers's triple-product theorem (`Set` version).** If a finite group `G` satisfies
`Group.HasMinRepDim G d` and `A B C : Set G` satisfy
`(Fintype.card G : ℝ) ^ 3 < d * A.ncard * B.ncard * C.ncard`, then `A * B * C = Set.univ`. -/
theorem HasMinRepDim.mul_mul_eq_univ {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hd : HasMinRepDim G d) {A B C : Set G}
    (hcard : (Fintype.card G : ℝ) ^ 3 < (d : ℝ) * A.ncard * B.ncard * C.ncard) :
    A * B * C = Set.univ := by
  classical
  let X : Finset G := A.toFinset
  let Y : Finset G := B.toFinset
  let Z : Finset G := C.toFinset
  have hcard' : (Fintype.card G : ℝ) ^ 3 < (d : ℝ) * X.card * Y.card * Z.card := by
    simpa [X, Y, Z, Set.ncard_eq_toFinset_card'] using hcard
  have hcoe := congrArg (fun S : Finset G ↦ (S : Set G)) (hd.mul_mul_eq_univ_finset hcard')
  simpa [X, Y, Z, Finset.coe_mul] using hcoe

end ConvolutionAndTripleProduct

end Group

/-! ### 3. All-characteristic Jordan–Schur bound for `SL(2, k)` -/

namespace Matrix.SpecialLinearGroup

section AllCharJordanSchur

open _root_.Matrix.SpecialLinearGroup

private lemma transvection_conj_upper_lower_char {k : Type*} [Field k] (x : k) :
    let S : SL(2, k) := ⟨Matrix.of ![![0, -1], ![1, 0]], by
      rw [Matrix.det_fin_two]; simp⟩
    S * transvection (zero_ne_one' (Fin 2)) x * S⁻¹ =
      transvection (one_ne_zero' (Fin 2)) (-x) := by
  intro S
  apply Subtype.ext
  have hSinv : ((S⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = Matrix.of ![![0, 1], ![-1, 0]] := by
    rw [coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.adjugate_fin_two]
  rw [coe_mul, coe_mul, hSinv, transvection_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

private lemma diag2nUnit_mul_transvection_mul_inv_char {k : Type*} [Field k] (t : kˣ) (x : k) :
    diag2nUnit (zero_ne_one' (Fin 2)) t * transvection (zero_ne_one' (Fin 2)) x *
      (diag2nUnit (zero_ne_one' (Fin 2)) t)⁻¹ =
      transvection (zero_ne_one' (Fin 2)) ((t : k) ^ 2 * x) := by
  rw [diag2nUnit_inv]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2nUnit_coe, diag2nUnit_coe, transvection_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
  ring

private lemma exists_upper_transvection_ne_id_char {k E V : Type*}
    [Field k] [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E SL(2, k) V) (hnt : ∃ g : SL(2, k), ρ g ≠ LinearMap.id) :
    ∃ x₀ : k, ρ (transvection (zero_ne_one' (Fin 2)) x₀) ≠ LinearMap.id := by
  by_contra! hall
  obtain ⟨g, hg⟩ := hnt
  apply hg
  refine Matrix.SL2.transvection_induction (fun M : SL(2, k) ↦ ρ M = LinearMap.id) ?_ ?_ g
  · intro i j hij a
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hall a
    · let S : SL(2, k) := ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; simp⟩
      have hconj : transvection (one_ne_zero' (Fin 2)) a =
          S * transvection (zero_ne_one' (Fin 2)) (-a) * S⁻¹ := by
        simpa [S] using (transvection_conj_upper_lower_char (-a)).symm
      rw [hconj, map_mul, map_mul, hall (-a)]
      have hinv : ρ S * LinearMap.id * ρ S⁻¹ = ρ (S * S⁻¹) := by rw [map_mul]; rfl
      rw [hinv, mul_inv_cancel, map_one]; rfl
    · exact absurd rfl hij
  · intro A B hA hB
    rw [map_mul, hA, hB]; rfl

/-- **Characteristic-`2` Jordan–Schur lower bound for `SL(2, k)`.** Over a finite field `k` of
characteristic `2` and an algebraically closed field `E` of characteristic `0`, every nontrivial
finite-dimensional `E`-representation of `SL(2, k)` has dimension at least `Fintype.card k - 1`. -/
theorem finrank_ge_sub_one_of_charTwo {k E V : Type*}
    [Field k] [Fintype k] [CharP k 2]
    [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E SL(2, k) V) (hnt : ∃ g : SL(2, k), ρ g ≠ LinearMap.id) :
    Fintype.card k - 1 ≤ Module.finrank E V := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_upper_transvection_ne_id_char ρ hnt
  let uHom : Multiplicative k →* SL(2, k) :=
    { toFun := fun x ↦ transvection (zero_ne_one' (Fin 2)) (Multiplicative.toAdd x)
      map_one' := transvection_coeff_zero _
      map_mul' := fun x y ↦ transvection_add _ (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  obtain ⟨v₀, χm, hv₀_ne, hχ_x₀, hχm⟩ :=
    exists_common_eigenvector_of_commGroup (ρ.comp uHom) (a₀ := Multiplicative.ofAdd x₀) hx₀
  let u : k → SL(2, k) := fun x ↦ transvection (zero_ne_one' (Fin 2)) x
  let χ : k → E := fun x ↦ χm (Multiplicative.ofAdd x)
  have hχ_add : ∀ x y : k, χ (x + y) = χ x * χ y := fun x y ↦
    χm.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  let vec : kˣ → V := fun t ↦ ρ (diag2nUnit (zero_ne_one' (Fin 2)) t) v₀
  let charT : kˣ → k → E := fun t x ↦ χ (((t⁻¹ : kˣ) : k) ^ 2 * x)
  have hvec_ne : ∀ t : kˣ, vec t ≠ 0 := fun t h0 ↦ hv₀_ne <| by
    have h1 := congrArg (ρ (diag2nUnit (zero_ne_one' (Fin 2)) t)⁻¹) h0
    have h2 : ρ (diag2nUnit (zero_ne_one' (Fin 2)) t)⁻¹ (vec t) = v₀ := by
      change (ρ (diag2nUnit (zero_ne_one' (Fin 2)) t)⁻¹ *
        ρ (diag2nUnit (zero_ne_one' (Fin 2)) t)) v₀ = v₀
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    exact h2.symm.trans (by simpa using h1)
  have hχ : ∀ x : k, ρ (u x) v₀ = χ x • v₀ := fun x ↦ hχm (Multiplicative.ofAdd x)
  have hvec_eig : ∀ (t : kˣ) (x : k), ρ (u x) (vec t) = charT t x • vec t := fun t x ↦ by
    let d := diag2nUnit (zero_ne_one' (Fin 2)) t
    have hconj : u x * d = d * u (((t⁻¹ : kˣ) : k) ^ 2 * x) := by
      have hc := diag2nUnit_mul_transvection_mul_inv_char t (((t⁻¹ : kˣ) : k) ^ 2 * x)
      have hmul1 : (t : k) ^ 2 * (((t⁻¹ : kˣ) : k) ^ 2 * x) = x := by
        rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      rw [hmul1] at hc
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm
    calc ρ (u x) (vec t) = ρ (u x * d) v₀ := by rw [map_mul]; rfl
      _ = ρ d (ρ (u (((t⁻¹ : kˣ) : k) ^ 2 * x)) v₀) := by rw [hconj, map_mul]; rfl
      _ = charT t x • vec t := by rw [hχ, map_smul]
  have hcharT_inj : Function.Injective charT := fun t₁ t₂ hEq ↦ by
    by_contra hne
    set a : k := ((t₁⁻¹ : kˣ) : k) ^ 2 - ((t₂⁻¹ : kˣ) : k) ^ 2
    have hdiff : a ≠ 0 := fun h0 ↦ hne <| inv_injective <| Units.ext <| by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
      · exact h
      · exact h.trans (neg_eq_iff_add_eq_zero.mpr (by
          rw [← two_mul, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_mul]))
    set y : k := ((t₂⁻¹ : kˣ) : k) ^ 2 * (a⁻¹ * x₀)
    have hsub : χ (((t₁⁻¹ : kˣ) : k) ^ 2 * (a⁻¹ * x₀)) = χ x₀ * χ y := by
      rw [← hχ_add]; congr 1
      linear_combination (by rw [← mul_assoc, mul_inv_cancel₀ hdiff, one_mul] : a * (a⁻¹ * x₀) = x₀)
    have hχ_ne0 : χ y ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have h1 := hχ_add y (-y)
      rwa [add_neg_cancel, show χ 0 = 1 from χm.map_one, h0, zero_mul] at h1
    exact hχ_x₀ (mul_right_cancel₀ hχ_ne0 ((hsub.symm.trans (congrFun hEq (a⁻¹ * x₀))).trans
      (one_mul (χ y)).symm))
  rw [← Fintype.card_units]
  exact (linearIndependent_of_distinct_characters (fun x ↦ ρ (u x)) vec charT
    hvec_ne hvec_eig hcharT_inj).fintype_card_le_finrank

/-- **All-characteristic Jordan–Schur lower bound for `SL(2, k)`.** Over any finite field `k` (of
odd or even characteristic) and any algebraically closed field `E` of characteristic `0`, every
nontrivial finite-dimensional `E`-representation of `SL(2, k)` has dimension at least
`(Fintype.card k - 1) / 2`. -/
theorem finrank_ge_half_of_nontrivial_representation {k E V : Type*}
    [Field k] [Fintype k]
    [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : Representation E SL(2, k) V) (hnt : ∃ g : SL(2, k), ρ g ≠ LinearMap.id) :
    (Fintype.card k - 1) / 2 ≤ Module.finrank E V := by
  by_cases h2 : (2 : k) = 0
  · have hdvd : ringChar k ∣ 2 := by
      refine CharP.cast_eq_zero_iff k (ringChar k) 2 |>.mp ?_
      simpa using h2
    have hprime : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
    have hrc2 : ringChar k = 2 :=
      ((Nat.Prime.dvd_iff_eq Nat.prime_two hprime.ne_one).mp hdvd).symm
    have : CharP k 2 := hrc2 ▸ inferInstanceAs (CharP k (ringChar k))
    exact (Nat.div_le_self _ _).trans (finrank_ge_sub_one_of_charTwo ρ hnt)
  · have : NeZero (2 : k) := ⟨h2⟩
    exact finrank_ge_of_nontrivial_representation ρ hnt

/-- Over any finite field `k`, `SL(2, k)` has minimum nontrivial complex representation dimension
at least `(Fintype.card k - 1) / 2`. -/
theorem hasMinRepDim_half (k : Type*) [Field k] [Fintype k] :
    Group.HasMinRepDim SL(2, k) ((Fintype.card k - 1) / 2) :=
  fun _ _ _ _ ρ hnt ↦ finrank_ge_half_of_nontrivial_representation ρ hnt

/-- **Unconditional triple-product theorem for `SL(2, k)` across all characteristics.** Over any
finite field `k`, if `A B C : Set SL(2, k)` satisfy
`(Fintype.card SL(2, k) : ℝ) ^ 3 < (((Fintype.card k - 1) / 2 : ℕ) : ℝ) * A.ncard * B.ncard *
  C.ncard`, then `A * B * C = Set.univ`. -/
theorem mul_mul_eq_univ_of_ncard_gt {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {A B C : Set SL(2, k)}
    (hcard : (Fintype.card SL(2, k) : ℝ) ^ 3 <
      (((Fintype.card k - 1) / 2 : ℕ) : ℝ) * A.ncard * B.ncard * C.ncard) :
    A * B * C = Set.univ :=
  (hasMinRepDim_half k).mul_mul_eq_univ hcard

/-- Variant of `PaperLib.Matrix.SpecialLinearGroup.mul_mul_eq_univ_of_ncard_gt` phrased via
`Nat.card`, requiring no `[DecidableEq k]` assumption. -/
theorem mul_mul_eq_univ_of_natCard_lt {k : Type*} [Field k] [Fintype k]
    {A B C : Set SL(2, k)}
    (hcard : (Nat.card SL(2, k) : ℝ) ^ 3 <
      (((Fintype.card k - 1) / 2 : ℕ) : ℝ) * A.ncard * B.ncard * C.ncard) :
    A * B * C = Set.univ := by
  classical
  rw [Nat.card_eq_fintype_card] at hcard
  exact mul_mul_eq_univ_of_ncard_gt hcard

end AllCharJordanSchur

end Matrix.SpecialLinearGroup

/-! ### 4. Benchmark and sharpness witnesses -/

namespace Group

/-- **Abelian obstruction to quasirandomness.** No nontrivial finite commutative group satisfies
`Group.HasMinRepDim G 2`, because every nontrivial finite commutative group admits a nontrivial
`1`-dimensional complex character representation. -/
theorem not_hasMinRepDim_two_of_commGroup (G : Type*) [CommGroup G] [Finite G] [Nontrivial G] :
    ¬ HasMinRepDim G 2 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  intro hd
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let reg : Representation ℂ G (G → ℂ) :=
    { toFun := fun g ↦
        { toFun := fun f x ↦ f (g⁻¹ * x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by ext f x; simp
      map_mul' := fun g h ↦ by ext f x; simp [mul_assoc] }
  have hreg_nt : reg g₀ ≠ LinearMap.id := by
    intro hEq
    let f₀ : G → ℂ := fun x ↦ if x = 1 then 1 else 0
    have hval := congrFun (LinearMap.congr_fun hEq f₀) g₀
    simp only [reg, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      inv_mul_cancel, ↓reduceIte, LinearMap.id_apply, f₀] at hval
    split_ifs at hval with h1
    · exact hg₀ h1
    · exact one_ne_zero hval
  obtain ⟨_v₀, χ, _hv₀_ne, hχ_g₀, _hχ⟩ := exists_common_eigenvector_of_commGroup reg hreg_nt
  let ρ₁ : Representation ℂ G ℂ :=
    { toFun := fun g ↦ LinearMap.mulLeft ℂ (χ g)
      map_one' := LinearMap.ext fun z ↦ by simp
      map_mul' := fun g h ↦ LinearMap.ext fun z ↦ by simp [mul_apply_eq_comp] }
  have hρ₁_nt : ρ₁ g₀ ≠ LinearMap.id := by
    intro hEq
    have hval := LinearMap.congr_fun hEq (1 : ℂ)
    simp only [ρ₁, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeft_apply, mul_one,
      LinearMap.id_apply] at hval
    exact hχ_g₀ hval
  have hle := hd ℂ ρ₁ ⟨g₀, hρ₁_nt⟩
  rw [Module.finrank_self] at hle
  omega

/-- Concrete non-abelian quasirandomness witness: `SL(2, ZMod 5)` (the binary icosahedral group of
order `120`) has minimum nontrivial complex representation dimension at least `2`. -/
theorem hasMinRepDim_sl2_zmod_five : HasMinRepDim SL(2, ZMod 5) 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa [ZMod.card 5] using Matrix.SpecialLinearGroup.hasMinRepDim_half (ZMod 5)

end Group

end PaperLib
