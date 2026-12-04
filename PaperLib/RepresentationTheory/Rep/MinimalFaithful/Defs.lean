module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Lattice.Nat
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.RealForm
public import TauCeti.RepresentationTheory.RestrictScalars

import PaperLib.GroupTheory.Perm.AlternatingEmbedding
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Minimal Faithful Representation Dimensions, Permutation Degrees, and Realification

This module develops the foundational invariants for minimal faithful linear representations and
minimal faithful permutation actions of groups, together with realification and complex conjugation
of complex representations:

1. **Minimal faithful representation dimension (`PaperLib.Representation.minFaithfulDim`)**:
   - `PaperLib.Representation.minFaithfulDim`: the least natural number $n$ such that $G$ admits an
     injective $k$-linear representation on $\mathrm{Fin}\,n \to k$ (with `sInf ∅ = 0` in
     $\mathbb{N}$).
   - `PaperLib.Representation.minFaithfulDim_le_finrank`: any injective finite-dimensional
     representation $(\rho, V)$ bounds `minFaithfulDim k G ≤ Module.finrank k V`.
   - `PaperLib.Representation.exists_faithful_rep_minFaithfulDim`: every finite group $G$ attains
     `minFaithfulDim k G`, witnessed via the regular representation `Representation.leftRegular`.
   - `PaperLib.Representation.minFaithfulDim_le_of_injective`,
     `PaperLib.Representation.minFaithfulDim_congr`,
     `PaperLib.Representation.minFaithfulDim_eq_zero_of_subsingleton`,
     `PaperLib.Representation.minFaithfulDim_pos_of_nontrivial`: subgroup monotonicity, isomorphism
     invariance, and trivial/nontrivial bounds.
   - `PaperLib.Representation.minFaithfulDim_real_le_two_mul_complex`: scalar restriction yields
     `minFaithfulDim ℝ G ≤ 2 * minFaithfulDim ℂ G` for finite groups.

2. **Minimal permutation degree (`PaperLib.Group.minPermDeg`)**:
   - `PaperLib.Group.minPermDeg`: the least natural number $n$ such that $G$ embeds into
     $\mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$.
   - `PaperLib.Group.minPermDeg_le_card`, `PaperLib.Group.exists_injective_perm_minPermDeg`,
     `PaperLib.Group.minPermDeg_le_of_injective`, `PaperLib.Group.minPermDeg_congr`,
     `PaperLib.Group.minPermDeg_eq_zero_of_subsingleton`,
     `PaperLib.Group.minPermDeg_pos_of_nontrivial`: cardinality upper bound, Cayley attainment for
     finite groups, subgroup monotonicity, and isomorphism invariance.
   - `PaperLib.Group.minPermDeg_perm_fin_one`, `PaperLib.Group.minPermDeg_perm_fin`: exact minimal
     permutation degrees of symmetric groups ($\mu(S_1) = 0$ and $\mu(S_n) = n$ for $n \neq 1$).
   - `PaperLib.Group.minPermDeg_alternatingGroup_fin`: $\mu(A_n) = n$ for all $n \ge 3$.
   - `PaperLib.Group.minPermDeg_alternatingGroup_prod`,
     `PaperLib.Group.minPermDeg_alternatingGroup_fin_eight_prod_twelve`: additivity
     $\mu(A_m \times A_n) = m + n$ for $m, n \ge 5$, specializing to $\mu(A_8 \times A_{12}) = 20$.

3. **Realification, complex conjugate representations, and realizability over $\mathbb{R}$**:
   - `PaperLib.Complex.Conjugate`: the complex conjugate vector space $\overline{V}$ of a complex
     vector space $V$, with its `AddCommGroup`, `Module ℂ`, and `FiniteDimensional ℂ` instances.
   - `PaperLib.Representation.realification`, `PaperLib.Representation.finrank_realification`:
     realification `ρ.restrictScalars ℝ` and dimension doubling
     `Module.finrank ℝ V = 2 * Module.finrank ℂ V`.
   - `PaperLib.Representation.conjugate`, `PaperLib.Representation.character_conjugate`: the
     conjugate complex representation $\overline{\rho}$ on $\overline{V}$ and its conjugated trace
     character.
   - `PaperLib.Representation.baseChangeRealificationEquiv`: canonical complexification isomorphism
     $\mathbb{C} \otimes_{\mathbb{R}} V_{\mathbb{R}} \simeq \rho \times \overline{\rho}$.
   - `PaperLib.Representation.IsRealizableOverReal.conj_character`,
     `PaperLib.Representation.IsRealizableOverReal.conjugate_character`,
     `PaperLib.Representation.not_isRealizableOverReal_of_conj_character_ne`,
     `PaperLib.Representation.not_isRealizableOverReal_of_conjugate_character_ne`: character-reality
     obstructions to `Representation.IsRealizableOverReal`, illustrated on
     `PaperLib.Representation.zmodFourCharRep` for the cyclic group of order $4$.

## Main declarations

- `PaperLib.Representation.minFaithfulDim`, `PaperLib.Representation.minFaithfulDim_def`,
  `PaperLib.Representation.minFaithfulDim_le_finrank`,
  `PaperLib.Representation.exists_faithful_rep_minFaithfulDim`,
  `PaperLib.Representation.minFaithfulDim_le_of_injective`,
  `PaperLib.Representation.minFaithfulDim_congr`,
  `PaperLib.Representation.minFaithfulDim_eq_zero_of_subsingleton`,
  `PaperLib.Representation.minFaithfulDim_pos_of_exists`,
  `PaperLib.Representation.minFaithfulDim_pos_of_nontrivial`,
  `PaperLib.Representation.minFaithfulDim_real_le_two_mul_complex`
- `PaperLib.Group.minPermDeg`, `PaperLib.Group.minPermDeg_def`,
  `PaperLib.Group.minPermDeg_le_card`, `PaperLib.Group.exists_injective_perm_minPermDeg`,
  `PaperLib.Group.minPermDeg_le_of_injective`, `PaperLib.Group.minPermDeg_congr`,
  `PaperLib.Group.minPermDeg_eq_zero_of_subsingleton`, `PaperLib.Group.minPermDeg_pos_of_exists`,
  `PaperLib.Group.minPermDeg_pos_of_nontrivial`, `PaperLib.Group.minPermDeg_perm_fin_one`,
  `PaperLib.Group.minPermDeg_perm_fin`, `PaperLib.Group.minPermDeg_alternatingGroup_fin`,
  `PaperLib.Group.minPermDeg_alternatingGroup_prod`,
  `PaperLib.Group.minPermDeg_alternatingGroup_fin_eight_prod_twelve`
- `PaperLib.Complex.Conjugate`, `PaperLib.Complex.Conjugate.basis`,
  `PaperLib.Complex.Conjugate.finrank_eq`, `PaperLib.Representation.realification`,
  `PaperLib.Representation.realification_def`, `PaperLib.Representation.realification_apply`,
  `PaperLib.Representation.finrank_realification`, `PaperLib.Representation.conjugate`,
  `PaperLib.Representation.conjugate_def`, `PaperLib.Representation.conjugate_apply`,
  `PaperLib.Representation.character_conjugate`,
  `PaperLib.Representation.baseChangeRealificationEquiv`,
  `PaperLib.Representation.baseChangeRealificationEquiv_tmul`,
  `PaperLib.Representation.baseChangeRealificationEquiv_symm_apply`,
  `PaperLib.Representation.IsRealizableOverReal.conj_character`,
  `PaperLib.Representation.IsRealizableOverReal.conjugate_character`,
  `PaperLib.Representation.not_isRealizableOverReal_of_conj_character_ne`,
  `PaperLib.Representation.not_isRealizableOverReal_of_conjugate_character_ne`,
  `PaperLib.Representation.zmodFourCharRep`,
  `PaperLib.Representation.minFaithfulDim_complex_zmod_four`,
  `PaperLib.Representation.minFaithfulDim_real_zmod_four`, `PaperLib.Group.minPermDeg_zmod_four`,
  `PaperLib.Representation.not_isRealizableOverReal_zmodFourCharRep`
-/

public section

open Module
open scoped TensorProduct

/-! ### 1. Minimal Faithful Representation Dimension -/

namespace PaperLib.Representation

section MinFaithfulDim

/-- The **minimal faithful representation dimension** of a group $G$ over a field $k$: the least
$n \in \mathbb{N}$ such that $G$ admits an injective $k$-linear representation on
$\mathrm{Fin}\,n \to k$ (returning $0$ when no finite-dimensional faithful representation exists).
-/
@[expose]
noncomputable def minFaithfulDim (k : Type*) [Field k] (G : Type*) [Group G] : ℕ :=
  sInf { n : ℕ | ∃ ρ : Representation k G (Fin n → k), Function.Injective ρ }

/-- Definitional unfolding of `PaperLib.Representation.minFaithfulDim`. -/
theorem minFaithfulDim_def (k : Type*) [Field k] (G : Type*) [Group G] :
    minFaithfulDim k G =
      sInf { n : ℕ | ∃ ρ : Representation k G (Fin n → k), Function.Injective ρ } :=
  rfl

private theorem exists_faithful_rep_of_finiteDimensional {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hρ : Function.Injective ρ) :
    ∃ ρ' : Representation k G (Fin (Module.finrank k V) → k), Function.Injective ρ' := by
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  refine ⟨(e.conjAlgEquiv k : Module.End k V →*
    Module.End k (Fin (Module.finrank k V) → k)).comp ρ, ?_⟩
  exact (e.conjAlgEquiv k).injective.comp hρ

/-- Any injective finite-dimensional $k$-representation $(\rho, V)$ of $G$ bounds
`PaperLib.Representation.minFaithfulDim k G ≤ Module.finrank k V`. -/
theorem minFaithfulDim_le_finrank {k G V : Type*} [Field k] [Group G] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hρ : Function.Injective ρ) :
    minFaithfulDim k G ≤ Module.finrank k V :=
  Nat.sInf_le (exists_faithful_rep_of_finiteDimensional ρ hρ)

private theorem leftRegular_injective (k G : Type*) [Field k] [Group G] :
    Function.Injective (_root_.Representation.leftRegular k G) := by
  intro g₁ g₂ h
  have h1 := DFunLike.congr_fun h (MonoidAlgebra.single (1 : G) (1 : k))
  simp only [_root_.Representation.leftRegular, _root_.Representation.ofMulAction_single,
    smul_eq_mul, mul_one] at h1
  by_contra hne
  have hc := congrArg (fun x : MonoidAlgebra k G ↦ x.coeff g₁) h1
  simp [hne] at hc

/-- Every finite group $G$ admits a faithful representation over $k$ of dimension
`PaperLib.Representation.minFaithfulDim k G`. -/
theorem exists_faithful_rep_minFaithfulDim (k : Type*) [Field k] (G : Type*) [Group G]
    [Finite G] :
    ∃ ρ : Representation k G (Fin (minFaithfulDim k G) → k), Function.Injective ρ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hFD : FiniteDimensional k (MonoidAlgebra k G) :=
    (MonoidAlgebra.basis G k).finiteDimensional_of_finite
  obtain ⟨ρ', hρ'⟩ :=
    exists_faithful_rep_of_finiteDimensional (_root_.Representation.leftRegular k G)
      (leftRegular_injective k G)
  have hne : { n : ℕ | ∃ ρ : Representation k G (Fin n → k), Function.Injective ρ }.Nonempty :=
    ⟨Module.finrank k (MonoidAlgebra k G), ρ', hρ'⟩
  exact Nat.sInf_mem hne

/-- If $f : H \to^* G$ is injective and $G$ is finite, then
`PaperLib.Representation.minFaithfulDim k H ≤ PaperLib.Representation.minFaithfulDim k G`. -/
theorem minFaithfulDim_le_of_injective (k : Type*) [Field k] {H G : Type*} [Group H] [Group G]
    [Finite G] (f : H →* G) (hf : Function.Injective f) :
    minFaithfulDim k H ≤ minFaithfulDim k G := by
  obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim k G
  exact Nat.sInf_le ⟨ρ.comp f, hρ.comp hf⟩

/-- Isomorphic groups have the same minimal faithful representation dimension over $k$. -/
theorem minFaithfulDim_congr (k : Type*) [Field k] {H G : Type*} [Group H] [Group G]
    (e : H ≃* G) :
    minFaithfulDim k H = minFaithfulDim k G := by
  rw [minFaithfulDim_def, minFaithfulDim_def]
  congr 1
  ext n
  exact ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ.comp e.symm.toMonoidHom, hρ.comp e.symm.injective⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ.comp e.toMonoidHom, hσ.comp e.injective⟩⟩

/-- The minimal faithful representation dimension of a subsingleton group is $0$. -/
@[simp]
theorem minFaithfulDim_eq_zero_of_subsingleton (k : Type*) [Field k] (G : Type*) [Group G]
    [Subsingleton G] :
    minFaithfulDim k G = 0 :=
  Nat.eq_zero_of_le_zero <|
    Nat.sInf_le ⟨_root_.Representation.trivial k G (Fin 0 → k),
      Function.injective_of_subsingleton _⟩

/-- If a nontrivial group $G$ admits at least one finite-dimensional faithful representation over
$k$, then `0 < PaperLib.Representation.minFaithfulDim k G`. -/
theorem minFaithfulDim_pos_of_exists (k : Type*) [Field k] (G : Type*) [Group G] [Nontrivial G]
    (hex : ∃ n : ℕ, ∃ ρ : Representation k G (Fin n → k), Function.Injective ρ) :
    0 < minFaithfulDim k G := by
  have hne : { n : ℕ | ∃ ρ : Representation k G (Fin n → k), Function.Injective ρ }.Nonempty :=
    hex
  obtain ⟨ρ, hρ⟩ :
      ∃ ρ : Representation k G (Fin (minFaithfulDim k G) → k), Function.Injective ρ :=
    Nat.sInf_mem hne
  by_contra! h0
  have hzero : minFaithfulDim k G = 0 := Nat.eq_zero_of_le_zero h0
  generalize hd : minFaithfulDim k G = d at ρ hρ
  rw [hd] at hzero
  subst hzero
  obtain ⟨g₁, g₂, hne_g⟩ := exists_pair_ne G
  exact hne_g (hρ (LinearMap.ext fun v ↦ Subsingleton.elim (ρ g₁ v) (ρ g₂ v)))

/-- Every nontrivial finite group has positive minimal faithful representation dimension over any
field $k$. -/
theorem minFaithfulDim_pos_of_nontrivial (k : Type*) [Field k] (G : Type*) [Group G]
    [Finite G] [Nontrivial G] :
    0 < minFaithfulDim k G :=
  minFaithfulDim_pos_of_exists k G ⟨_, exists_faithful_rep_minFaithfulDim k G⟩

/-- For any finite group $G$, restricting scalars from $\mathbb{C}$ to $\mathbb{R}$ gives
`PaperLib.Representation.minFaithfulDim ℝ G ≤ 2 * PaperLib.Representation.minFaithfulDim ℂ G`. -/
theorem minFaithfulDim_real_le_two_mul_complex (G : Type*) [Group G] [Finite G] :
    minFaithfulDim ℝ G ≤ 2 * minFaithfulDim ℂ G := by
  obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim ℂ G
  have hinj : Function.Injective (ρ.restrictScalars ℝ) := by
    refine fun g₁ g₂ h ↦ hρ (LinearMap.ext fun v ↦ ?_)
    have hv := LinearMap.congr_fun h v
    rwa [_root_.Representation.restrictScalars_apply (R := ℝ),
      _root_.Representation.restrictScalars_apply (R := ℝ)] at hv
  calc
    minFaithfulDim ℝ G
        ≤ Module.finrank ℝ (Fin (minFaithfulDim ℂ G) → ℂ) :=
          minFaithfulDim_le_finrank (ρ.restrictScalars ℝ) hinj
    _ = 2 * Module.finrank ℂ (Fin (minFaithfulDim ℂ G) → ℂ) :=
          finrank_real_of_complex _
    _ = 2 * minFaithfulDim ℂ G := by simp

end MinFaithfulDim

end PaperLib.Representation

/-! ### 2. Minimal Permutation Degree -/

namespace PaperLib.Group

section MinPermDeg

/-- The **minimal permutation degree** $\mu(G)$ of a group $G$: the least $n \in \mathbb{N}$ such
that $G$ embeds injectively into $\mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ (returning $0$ when no
finite faithful permutation representation exists). -/
@[expose]
noncomputable def minPermDeg (G : Type*) [Group G] : ℕ :=
  sInf { n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ }

/-- Definitional unfolding of `PaperLib.Group.minPermDeg`. -/
theorem minPermDeg_def (G : Type*) [Group G] :
    minPermDeg G =
      sInf { n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ } :=
  rfl

/-- Any injective homomorphism $\varphi : G \to^* \mathrm{Equiv.Perm}\,\alpha$ into permutations
of a finite type $\alpha$ bounds `PaperLib.Group.minPermDeg G ≤ Nat.card α`. -/
theorem minPermDeg_le_card {G α : Type*} [Group G] [Finite α]
    (φ : G →* Equiv.Perm α) (hφ : Function.Injective φ) :
    minPermDeg G ≤ Nat.card α := by
  let e : α ≃ Fin (Nat.card α) := Finite.equivFin α
  exact Nat.sInf_le ⟨e.permCongrHom.toMonoidHom.comp φ, e.permCongrHom.injective.comp hφ⟩

/-- Every finite group $G$ admits an injective homomorphism into
$\mathrm{Equiv.Perm}(\mathrm{Fin}\,(\mathrm{PaperLib.Group.minPermDeg}\,G))$. -/
theorem exists_injective_perm_minPermDeg (G : Type*) [Group G] [Finite G] :
    ∃ φ : G →* Equiv.Perm (Fin (minPermDeg G)), Function.Injective φ := by
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  have hne : { n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ }.Nonempty :=
    ⟨Nat.card G, e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G),
      e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := G) (β := G))⟩
  exact Nat.sInf_mem hne

/-- If $f : H \to^* G$ is injective and $G$ is finite, then
`PaperLib.Group.minPermDeg H ≤ PaperLib.Group.minPermDeg G`. -/
theorem minPermDeg_le_of_injective {H G : Type*} [Group H] [Group G] [Finite G]
    (f : H →* G) (hf : Function.Injective f) :
    minPermDeg H ≤ minPermDeg G := by
  obtain ⟨φ, hφ⟩ := exists_injective_perm_minPermDeg G
  exact Nat.sInf_le ⟨φ.comp f, hφ.comp hf⟩

/-- Isomorphic groups have the same minimal permutation degree. -/
theorem minPermDeg_congr {H G : Type*} [Group H] [Group G] (e : H ≃* G) :
    minPermDeg H = minPermDeg G := by
  rw [minPermDeg_def, minPermDeg_def]
  congr 1
  ext n
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.comp e.symm.toMonoidHom, hφ.comp e.symm.injective⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp e.toMonoidHom, hψ.comp e.injective⟩⟩

/-- The minimal permutation degree of a subsingleton group is $0$. -/
@[simp]
theorem minPermDeg_eq_zero_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    minPermDeg G = 0 :=
  Nat.eq_zero_of_le_zero <|
    Nat.sInf_le ⟨(1 : G →* Equiv.Perm (Fin 0)), Function.injective_of_subsingleton _⟩

/-- If a nontrivial group $G$ embeds into $\mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ for some $n$,
then `0 < PaperLib.Group.minPermDeg G`. -/
theorem minPermDeg_pos_of_exists (G : Type*) [Group G] [Nontrivial G]
    (hex : ∃ n : ℕ, ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ) :
    0 < minPermDeg G := by
  have hne : { n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ }.Nonempty := hex
  obtain ⟨φ, hφ⟩ :
      ∃ φ : G →* Equiv.Perm (Fin (minPermDeg G)), Function.Injective φ :=
    Nat.sInf_mem hne
  by_contra! h0
  have hzero : minPermDeg G = 0 := Nat.eq_zero_of_le_zero h0
  generalize hd : minPermDeg G = d at φ hφ
  rw [hd] at hzero
  subst hzero
  obtain ⟨g₁, g₂, hne_g⟩ := exists_pair_ne G
  exact hne_g (hφ (Equiv.Perm.ext fun i ↦ i.elim0))

/-- Every nontrivial finite group has positive minimal permutation degree. -/
theorem minPermDeg_pos_of_nontrivial (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    0 < minPermDeg G :=
  minPermDeg_pos_of_exists G ⟨_, exists_injective_perm_minPermDeg G⟩

private theorem factorial_lt_factorial_div_two_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (n - 1).factorial < n.factorial / 2 := by
  have hpos : 0 < (n - 1).factorial := Nat.factorial_pos (n - 1)
  have hfact : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  rw [hfact]
  have hdvd : 2 ∣ n * (n - 1).factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) n
  exact (Nat.lt_div_iff_mul_lt' hdvd (n - 1).factorial).mpr (by nlinarith)

private theorem two_mul_le_factorial_div_two_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    2 * n ≤ n.factorial / 2 := by
  have hfact4 : 24 ≤ (n - 1).factorial :=
    le_trans (by decide) (Nat.factorial_le (by omega : 4 ≤ n - 1))
  have hfact : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have h4n : 2 * n * 2 ≤ n.factorial := by
    rw [hfact]
    nlinarith
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h4n

private theorem le_card_of_injective_alternatingGroup {n : ℕ} (hn : 3 ≤ n)
    {α : Type*} [Finite α] (φ : alternatingGroup (Fin n) →* Equiv.Perm α)
    (hφ : Function.Injective φ) :
    n ≤ Nat.card α := by
  by_contra! hlt
  have hFintype : Fintype α := Fintype.ofFinite α
  have hDec : DecidableEq α := Classical.decEq α
  have hNontriv : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hdvd : Nat.card (alternatingGroup (Fin n)) ∣ Nat.card (Equiv.Perm α) :=
    Subgroup.card_dvd_of_injective φ hφ
  rw [nat_card_alternatingGroup, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_perm, ← Nat.card_eq_fintype_card] at hdvd
  have hle : n.factorial / 2 ≤ (Nat.card α).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  have hfact_le : (Nat.card α).factorial ≤ (n - 1).factorial :=
    Nat.factorial_le (Nat.le_sub_one_of_lt hlt)
  exact absurd (hle.trans hfact_le) (not_le_of_gt (factorial_lt_factorial_div_two_of_three_le hn))

private theorem alternatingGroup_card_le_index_of_ne_top {n : ℕ} (hn : 5 ≤ n)
    {L : Subgroup (alternatingGroup (Fin n))} (hL : L ≠ ⊤) :
    n ≤ L.index := by
  have hSimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    (alternatingGroup.isNonabelianSimple_fin hn).toIsSimpleGroup
  have hcore : L.normalCore = ⊥ := by
    rcases L.normalCore_normal.eq_bot_or_eq_top with hbot | htop
    · exact hbot
    · exact absurd (top_le_iff.mp (htop ▸ L.normalCore_le)) hL
  have hdvd : Nat.card (alternatingGroup (Fin n)) ∣ L.index.factorial := by
    have h := L.index_normalCore_dvd_factorial_index
    rwa [hcore, Subgroup.index_bot] at h
  have hNontriv : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hle := Nat.le_of_dvd (Nat.factorial_pos L.index) hdvd
  rw [nat_card_alternatingGroup, Nat.card_fin] at hle
  have hlt := lt_of_lt_of_le (factorial_lt_factorial_div_two_of_three_le (by omega)) hle
  by_contra! hcontra
  exact absurd (Nat.factorial_le (Nat.le_sub_one_of_lt hcontra)) (not_le_of_gt hlt)

/-- For $n \ge 3$, the minimal permutation degree of the alternating group $A_n$ equals $n$. -/
theorem minPermDeg_alternatingGroup_fin {n : ℕ} (hn : 3 ≤ n) :
    minPermDeg (alternatingGroup (Fin n)) = n := by
  refine le_antisymm ?_ ?_
  · simpa using minPermDeg_le_card (alternatingGroup (Fin n)).subtype Subtype.val_injective
  · obtain ⟨φ, hφ⟩ := exists_injective_perm_minPermDeg (alternatingGroup (Fin n))
    simpa using le_card_of_injective_alternatingGroup hn φ hφ

/-- The minimal permutation degree of $\mathrm{Equiv.Perm}(\mathrm{Fin}\,1)$ is $0$. -/
theorem minPermDeg_perm_fin_one :
    minPermDeg (Equiv.Perm (Fin 1)) = 0 :=
  minPermDeg_eq_zero_of_subsingleton _

/-- For $n \neq 1$, the minimal permutation degree of $\mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ equals
$n$. -/
theorem minPermDeg_perm_fin {n : ℕ} (hn : n ≠ 1) :
    minPermDeg (Equiv.Perm (Fin n)) = n := by
  refine le_antisymm ?_ ?_
  · simpa using minPermDeg_le_card (MonoidHom.id (Equiv.Perm (Fin n))) (fun _ _ h ↦ h)
  · rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · omega
    · exact absurd rfl hn
    · by_cases hn3 : 3 ≤ n
      · calc
          n = minPermDeg (alternatingGroup (Fin n)) := (minPermDeg_alternatingGroup_fin hn3).symm
          _ ≤ minPermDeg (Equiv.Perm (Fin n)) :=
            minPermDeg_le_of_injective (alternatingGroup (Fin n)).subtype Subtype.val_injective
      · have hn2_eq : n = 2 := by omega
        subst hn2_eq
        obtain ⟨φ, hφ⟩ := exists_injective_perm_minPermDeg (Equiv.Perm (Fin 2))
        have hdvd : Nat.card (Equiv.Perm (Fin 2)) ∣
            Nat.card (Equiv.Perm (Fin (minPermDeg (Equiv.Perm (Fin 2))))) :=
          Subgroup.card_dvd_of_injective φ hφ
        simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hdvd
        by_contra! hlt
        rcases Nat.lt_trichotomy (minPermDeg (Equiv.Perm (Fin 2))) 1 with h0 | h1 | h2
        · have h0' : minPermDeg (Equiv.Perm (Fin 2)) = 0 := by omega
          rw [h0'] at hdvd
          norm_num at hdvd
        · rw [h1] at hdvd
          norm_num at hdvd
        · omega

private def alternatingProdPermHom (m n : ℕ) :
    alternatingGroup (Fin m) × alternatingGroup (Fin n) →* Equiv.Perm (Fin m ⊕ Fin n) where
  toFun p := Equiv.Perm.sumCongr p.1.1 p.2.1
  map_one' := Equiv.Perm.sumCongr_one
  map_mul' p q := (Equiv.Perm.sumCongr_mul p.1.1 p.2.1 q.1.1 q.2.1).symm

private theorem alternatingProdPermHom_injective (m n : ℕ) :
    Function.Injective (alternatingProdPermHom m n) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  refine Prod.ext (Subtype.ext (Equiv.Perm.ext fun i ↦ ?_))
    (Subtype.ext (Equiv.Perm.ext fun i ↦ ?_))
  · have hi := DFunLike.congr_fun h (Sum.inl i)
    simpa [alternatingProdPermHom] using hi
  · have hi := DFunLike.congr_fun h (Sum.inr i)
    simpa [alternatingProdPermHom] using hi

private def restrictPermOfInv {α : Type*} (S : Set α) (σ : Equiv.Perm α)
    (hS : ∀ x, σ x ∈ S ↔ x ∈ S) :
    Equiv.Perm S where
  toFun x := ⟨σ x.1, (hS x.1).mpr x.2⟩
  invFun x := ⟨σ⁻¹ x.1, (hS (σ⁻¹ x.1)).mp (by simp [x.2])⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private def restrictPermHom {G α : Type*} [Group G] (φ : G →* Equiv.Perm α)
    (S : Set α) (hS : ∀ g x, φ g x ∈ S ↔ x ∈ S) :
    G →* Equiv.Perm S where
  toFun g := restrictPermOfInv S (φ g) (hS g)
  map_one' := by ext x; simp [restrictPermOfInv]
  map_mul' g₁ g₂ := by ext x; simp [restrictPermOfInv]

@[simp]
private theorem restrictPermHom_apply {G α : Type*} [Group G] (φ : G →* Equiv.Perm α)
    (S : Set α) (hS : ∀ g x, φ g x ∈ S ↔ x ∈ S) (g : G) (x : S) :
    (restrictPermHom φ S hS g x).1 = φ g x.1 :=
  rfl

private theorem nat_card_le_of_injective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Injective f) :
    Nat.card α ≤ Nat.card β := by
  let hFinA : Fintype α := Fintype.ofFinite α
  let hFinB : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

private theorem free_action_card_orbit_quotient {C Ω : Type*} [Group C] [Finite C] [Finite Ω]
    [MulAction C Ω] (hfree : ∀ (y : Ω) (σ : C), σ • y = y → σ = 1) :
    Nat.card Ω = Nat.card (MulAction.orbitRel.Quotient C Ω) * Nat.card C := by
  classical
  let hFinC : Fintype C := Fintype.ofFinite C
  let hFinΩ : Fintype Ω := Fintype.ofFinite Ω
  let Q := MulAction.orbitRel.Quotient C Ω
  let π : Ω → Q := Quotient.mk (MulAction.orbitRel C Ω)
  have hfiber : ∀ q : Q, Fintype.card { y : Ω // π y = q } = Fintype.card C := by
    intro q
    let y₀ : Ω := Quotient.out q
    have hq : π y₀ = q := Quotient.out_eq q
    have hstab : MulAction.stabilizer C y₀ = ⊥ := by
      rw [eq_bot_iff]
      intro σ hσ
      exact hfree y₀ σ (MulAction.mem_stabilizer_iff.mp hσ)
    let e₁ : { y : Ω // π y = q } ≃ MulAction.orbit C y₀ :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y, Quotient.exact (hy.trans hq.symm)⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, (Quotient.sound hy).trans hq⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let e₂ := MulAction.orbitEquivQuotientStabilizer C y₀
    rw [Fintype.card_congr (e₁.trans e₂), ← Nat.card_eq_fintype_card,
      hstab, Nat.card_congr (QuotientGroup.quotientBot (G := C)).toEquiv, Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv π),
    Fintype.card_sigma]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

private theorem le_minPermDeg_alternatingGroup_prod_of_le {m n : ℕ}
    (hm : 5 ≤ m) (hn : 5 ≤ n) (hmn : m ≤ n) :
    m + n ≤ minPermDeg (alternatingGroup (Fin m) × alternatingGroup (Fin n)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_injective_perm_minPermDeg
    (alternatingGroup (Fin m) × alternatingGroup (Fin n))
  generalize _hp_eq : minPermDeg (alternatingGroup (Fin m) × alternatingGroup (Fin n)) = p at φ hφ
  by_contra! hp
  have hp2n : p < 2 * n := by omega
  let φ₁ : alternatingGroup (Fin m) →* Equiv.Perm (Fin p) :=
    φ.comp (MonoidHom.inl (alternatingGroup (Fin m)) (alternatingGroup (Fin n)))
  let φ₂ : alternatingGroup (Fin n) →* Equiv.Perm (Fin p) :=
    φ.comp (MonoidHom.inr (alternatingGroup (Fin m)) (alternatingGroup (Fin n)))
  have hφ₁ : Function.Injective φ₁ := fun a₁ a₂ h ↦ (Prod.ext_iff.mp (hφ h)).1
  have hφ₂ : Function.Injective φ₂ := fun b₁ b₂ h ↦ (Prod.ext_iff.mp (hφ h)).2
  have hcomm : ∀ (a : alternatingGroup (Fin m)) (b : alternatingGroup (Fin n)),
      φ₁ a * φ₂ b = φ₂ b * φ₁ a := fun a b ↦ by
    change φ (a, 1) * φ (1, b) = φ (1, b) * φ (a, 1)
    rw [← map_mul, ← map_mul]
    congr 1
  have hSimpleM : IsSimpleGroup (alternatingGroup (Fin m)) :=
    (alternatingGroup.isNonabelianSimple_fin hm).toIsSimpleGroup
  have hSimpleN : IsSimpleGroup (alternatingGroup (Fin n)) :=
    (alternatingGroup.isNonabelianSimple_fin hn).toIsSimpleGroup
  obtain ⟨b₀, hb₀⟩ := exists_ne (1 : alternatingGroup (Fin n))
  have hne : φ₂ b₀ ≠ 1 := fun h ↦ hb₀ (hφ₂ (h.trans (map_one φ₂).symm))
  obtain ⟨x, hx⟩ : ∃ x : Fin p, φ₂ b₀ x ≠ x := by
    by_contra! hall
    exact hne (Equiv.Perm.ext hall)
  let hActN : MulAction (alternatingGroup (Fin n)) (Fin p) := MulAction.compHom (Fin p) φ₂
  let O₂ : Set (Fin p) := MulAction.orbit (alternatingGroup (Fin n)) x
  have hnO₂ : n ≤ Nat.card O₂ := by
    let M := MulAction.stabilizer (alternatingGroup (Fin n)) x
    have hM : M ≠ ⊤ := fun htop ↦
      hx (MulAction.mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top b₀))
    have hnM := alternatingGroup_card_le_index_of_ne_top hn hM
    have hcardM : Nat.card O₂ = M.index :=
      (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin n)) x)).trans
        (Subgroup.index_eq_card M)
    omega
  have hO₂_mem : ∀ (a : alternatingGroup (Fin m)) (y : Fin p), φ₁ a y ∈ O₂ ↔ y ∈ O₂ := by
    suffices hfwd : ∀ (a : alternatingGroup (Fin m)) (y : Fin p), y ∈ O₂ → φ₁ a y ∈ O₂ by
      intro a y
      refine ⟨fun hy ↦ ?_, hfwd a y⟩
      have hinv := hfwd a⁻¹ (φ₁ a y) hy
      simpa [← map_mul] using hinv
    intro a y hy
    let O₂' : Set (Fin p) := MulAction.orbit (alternatingGroup (Fin n)) (φ₁ a x)
    have hcard_eq : Nat.card O₂' = Nat.card O₂ := by
      refine Nat.card_congr
        { toFun := fun z ↦ ⟨φ₁ a⁻¹ z.1, by
            obtain ⟨b, hb⟩ := z.2
            refine ⟨b, ?_⟩
            change φ₂ b x = φ₁ a⁻¹ z.1
            rw [← hb]
            change φ₂ b x = φ₁ a⁻¹ (φ₂ b (φ₁ a x))
            have ha : φ₁ a⁻¹ * φ₁ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
            rw [← Equiv.Perm.mul_apply, hcomm a⁻¹ b, Equiv.Perm.mul_apply,
              ← Equiv.Perm.mul_apply (φ₁ a⁻¹), ha, Equiv.Perm.one_apply]⟩
          invFun := fun z ↦ ⟨φ₁ a z.1, by
            obtain ⟨b, hb⟩ := z.2
            refine ⟨b, ?_⟩
            change φ₂ b (φ₁ a x) = φ₁ a z.1
            rw [← Equiv.Perm.mul_apply, ← hcomm a b, Equiv.Perm.mul_apply]
            exact congrArg (φ₁ a) hb⟩
          left_inv := fun z ↦ Subtype.ext (by
            change (φ₁ a * φ₁ a⁻¹) z.1 = z.1
            rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply])
          right_inv := fun z ↦ Subtype.ext (by
            change (φ₁ a⁻¹ * φ₁ a) z.1 = z.1
            rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]) }
    have heq : O₂' = O₂ := by
      by_contra hne_orb
      have hdisj : Disjoint O₂' O₂ := by
        rw [Set.disjoint_iff]
        rintro w ⟨hw', hw⟩
        exact hne_orb ((MulAction.orbit_eq_iff.mpr hw').symm.trans (MulAction.orbit_eq_iff.mpr hw))
      have hunion : Nat.card (O₂' ∪ O₂ : Set (Fin p)) = Nat.card O₂' + Nat.card O₂ := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← Set.toFinset_card, ← Set.toFinset_card, ← Set.toFinset_card, Set.toFinset_union]
        exact Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj)
      have hle_p : Nat.card (O₂' ∪ O₂ : Set (Fin p)) ≤ p := by
        simpa using nat_card_le_of_injective (α := (O₂' ∪ O₂ : Set (Fin p)))
          Subtype.val Subtype.val_injective
      omega
    have hmem' : φ₁ a y ∈ O₂' := by
      obtain ⟨b, rfl⟩ := hy
      exact ⟨b, by
        change φ₂ b (φ₁ a x) = φ₁ a (φ₂ b x)
        rw [← Equiv.Perm.mul_apply, ← hcomm a b, Equiv.Perm.mul_apply]⟩
    rwa [heq] at hmem'
  have hO₂_fix : ∀ (a : alternatingGroup (Fin m)) (z : Fin p), z ∉ O₂ → φ₁ a z = z := by
    let χ : alternatingGroup (Fin m) →* Equiv.Perm (O₂ᶜ : Set (Fin p)) :=
      restrictPermHom φ₁ (O₂ᶜ : Set (Fin p)) (fun a z ↦ not_congr (hO₂_mem a z))
    have hcard_compl : Nat.card (O₂ᶜ : Set (Fin p)) = p - Nat.card O₂ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card O₂ᶜ,
        Set.toFinset_compl, Finset.card_compl, Fintype.card_fin, Set.toFinset_card]
    have hnot_inj : ¬ Function.Injective χ := by
      intro hinj
      have hm_le := le_card_of_injective_alternatingGroup (by omega) χ hinj
      omega
    have hker_ne : χ.ker ≠ ⊥ := fun hbot ↦ hnot_inj ((MonoidHom.ker_eq_bot_iff χ).mp hbot)
    have hker_top : χ.ker = ⊤ := (MonoidHom.normal_ker χ).eq_bot_or_eq_top.resolve_left hker_ne
    intro a z hz
    have ha : a ∈ χ.ker := hker_top ▸ Subgroup.mem_top a
    exact congrArg Subtype.val (DFunLike.congr_fun ((MonoidHom.mem_ker.mp ha)) ⟨z, hz⟩)
  let ψ₁ : alternatingGroup (Fin m) →* Equiv.Perm O₂ :=
    restrictPermHom φ₁ O₂ hO₂_mem
  let ψ₂ : alternatingGroup (Fin n) →* Equiv.Perm O₂ :=
    restrictPermHom φ₂ O₂ (fun b y ↦
      ⟨fun hy ↦ by
        obtain ⟨b', hb'⟩ := hy
        change (φ₂ b') x = (φ₂ b) y at hb'
        exact ⟨b⁻¹ * b', by
          change φ₂ (b⁻¹ * b') x = y
          rw [map_mul, Equiv.Perm.mul_apply, hb', map_inv]
          exact Equiv.symm_apply_apply (φ₂ b) y⟩,
       fun hy ↦ by
        obtain ⟨b', hb'⟩ := hy
        change (φ₂ b') x = y at hb'
        exact ⟨b * b', by
          change φ₂ (b * b') x = φ₂ b y
          rw [map_mul, Equiv.Perm.mul_apply, hb']⟩⟩)
  have hψ₁_inj : Function.Injective ψ₁ := by
    intro a₁ a₂ ha
    apply hφ₁
    refine Equiv.Perm.ext fun z ↦ ?_
    by_cases hz : z ∈ O₂
    · exact congrArg Subtype.val (DFunLike.congr_fun ha ⟨z, hz⟩)
    · rw [hO₂_fix a₁ z hz, hO₂_fix a₂ z hz]
  have hcomm_ψ : ∀ a b, ψ₁ a * ψ₂ b = ψ₂ b * ψ₁ a := fun a b ↦ by
    refine Equiv.Perm.ext fun ⟨y, hy⟩ ↦ Subtype.ext (DFunLike.congr_fun (hcomm a b) y)
  let C : Subgroup (Equiv.Perm O₂) := Subgroup.centralizer (ψ₂.range : Set (Equiv.Perm O₂))
  let ψ₁C : alternatingGroup (Fin m) →* C :=
    ψ₁.codRestrict C fun a ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
      obtain ⟨b, rfl⟩ := hg
      exact (hcomm_ψ a b).symm
  have hψ₁C_inj : Function.Injective ψ₁C := fun a₁ a₂ h ↦
    hψ₁_inj (congrArg Subtype.val h)
  have h60C : 60 ≤ Nat.card C := by
    have hle := nat_card_le_of_injective ψ₁C hψ₁C_inj
    have hNontrivM : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [nat_card_alternatingGroup, Nat.card_fin] at hle
    have h60 : 60 ≤ m.factorial / 2 := Nat.div_le_div_right (c := 2) (Nat.factorial_le hm)
    omega
  have hO₂_trans : ∀ y₁ y₂ : O₂, ∃ b : alternatingGroup (Fin n), ψ₂ b y₁ = y₂ := by
    rintro ⟨y₁, b₁, rfl⟩ ⟨y₂, b₂, rfl⟩
    refine ⟨b₂ * b₁⁻¹, Subtype.ext ?_⟩
    change φ₂ (b₂ * b₁⁻¹) (φ₂ b₁ x) = φ₂ b₂ x
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
  let hActC : MulAction C O₂ := MulAction.compHom O₂ C.subtype
  have hfree : ∀ (y : O₂) (σ : C), σ • y = y → σ = 1 := by
    intro y σ hσy
    ext ⟨z, hz⟩
    obtain ⟨b, hb⟩ := hO₂_trans y ⟨z, hz⟩
    have hcent := Subgroup.mem_centralizer_iff.mp σ.2 (ψ₂ b) ⟨b, rfl⟩
    rw [← hb]
    have happ := DFunLike.congr_fun hcent.symm y
    change σ.1 (ψ₂ b y) = ψ₂ b (σ.1 y) at happ
    have happ2 : (ψ₂ b (σ.1 y)).1 = (ψ₂ b y).1 := congrArg (fun u : O₂ ↦ (ψ₂ b u).1) hσy
    rw [happ, happ2]
    rfl
  have hcard_prod := free_action_card_orbit_quotient (C := C) (Ω := O₂) hfree
  let Q := MulAction.orbitRel.Quotient C O₂
  let hSMulQ : SMul (alternatingGroup (Fin n)) Q :=
    { smul := fun b q ↦ Quotient.liftOn' q (fun y ↦ (⟦ψ₂ b y⟧ : Q)) fun y₁ y₂ hrel ↦ by
        obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp hrel
        apply Quotient.sound'
        rw [MulAction.orbitRel_apply]
        refine ⟨σ, ?_⟩
        have hcent := Subgroup.mem_centralizer_iff.mp σ.2 (ψ₂ b) ⟨b, rfl⟩
        have happ := DFunLike.congr_fun hcent y₂
        change ψ₂ b (σ.1 y₂) = σ.1 (ψ₂ b y₂) at happ
        change σ.1 (ψ₂ b y₂) = ψ₂ b y₁
        rw [← happ]
        exact congrArg (ψ₂ b) hσ }
  let hActQ : MulAction (alternatingGroup (Fin n)) Q :=
    { one_smul := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h y =>
          change (⟦ψ₂ 1 y⟧ : Q) = ⟦y⟧
          simp
      mul_smul := fun b₁ b₂ q ↦ by
        induction q using Quotient.inductionOn' with
        | h y =>
          change (⟦ψ₂ (b₁ * b₂) y⟧ : Q) = (⟦ψ₂ b₁ (ψ₂ b₂ y)⟧ : Q)
          simp }
  let x₀ : O₂ := ⟨x, MulAction.mem_orbit_self x⟩
  by_cases hQ2 : 2 ≤ Nat.card Q
  · have hNontrivQ : Nontrivial Q := by
      have hFinQ : Fintype Q := Fintype.ofFinite Q
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
      omega
    let q₀ : Q := ⟦x₀⟧
    obtain ⟨q₁, hq₁⟩ := exists_ne q₀
    have htransQ : MulAction.IsPretransitive (alternatingGroup (Fin n)) Q :=
      ⟨fun a₁ a₂ ↦ by
        induction a₁ using Quotient.inductionOn' with
        | h y₁ =>
          induction a₂ using Quotient.inductionOn' with
          | h y₂ =>
            obtain ⟨b, hb⟩ := hO₂_trans y₁ y₂
            exact ⟨b, by change (⟦ψ₂ b y₁⟧ : Q) = ⟦y₂⟧; rw [hb]⟩⟩
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) q₀ q₁
    have hStab : MulAction.stabilizer (alternatingGroup (Fin n)) q₀ ≠ ⊤ := fun htop ↦
      hq₁ (hb ▸ MulAction.mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top b))
    have hnQ : n ≤ Nat.card Q := by
      have hidx := alternatingGroup_card_le_index_of_ne_top hn hStab
      have hcardQ : Nat.card Q = (MulAction.stabilizer (alternatingGroup (Fin n)) q₀).index :=
        calc
          Nat.card Q
              = Nat.card (Set.univ : Set Q) := Nat.card_congr (Equiv.Set.univ Q).symm
          _ = Nat.card (MulAction.orbit (alternatingGroup (Fin n)) q₀) := by
                rw [MulAction.orbit_eq_univ (alternatingGroup (Fin n)) q₀]
          _ = Nat.card ((alternatingGroup (Fin n)) ⧸
                MulAction.stabilizer (alternatingGroup (Fin n)) q₀) :=
                Nat.card_congr (MulAction.orbitEquivQuotientStabilizer
                  (alternatingGroup (Fin n)) q₀)
          _ = (MulAction.stabilizer (alternatingGroup (Fin n)) q₀).index :=
                Subgroup.index_eq_card _
      omega
    have hle_O₂ : 2 * n ≤ Nat.card O₂ := by
      rw [hcard_prod]
      nlinarith
    have hle_p : Nat.card O₂ ≤ p := by
      simpa using nat_card_le_of_injective (α := O₂) Subtype.val Subtype.val_injective
    omega
  · have hSubQ : Subsingleton Q := by
      have hFinQ : Fintype Q := Fintype.ofFinite Q
      rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card]
      omega
    have hex_σ : ∀ b : alternatingGroup (Fin n), ∃ σ : C, σ.1 x₀ = ψ₂ b x₀ := fun b ↦ by
      have hrel : MulAction.orbitRel C O₂ (ψ₂ b x₀) x₀ :=
        Quotient.exact (Subsingleton.elim (⟦ψ₂ b x₀⟧ : Q) ⟦x₀⟧)
      exact MulAction.mem_orbit_iff.mp hrel
    have huniq_σ : ∀ (b : alternatingGroup (Fin n)) (σ₁ σ₂ : C),
        σ₁.1 x₀ = ψ₂ b x₀ → σ₂.1 x₀ = ψ₂ b x₀ → σ₁ = σ₂ := by
      intro b σ₁ σ₂ h₁ h₂
      have hinv : (σ₁⁻¹ * σ₂) • x₀ = x₀ := by
        change σ₁.1⁻¹ (σ₂.1 x₀) = x₀
        rw [h₂, ← h₁]
        exact Equiv.symm_apply_apply σ₁.1 x₀
      exact eq_of_inv_mul_eq_one (hfree x₀ (σ₁⁻¹ * σ₂) hinv)
    let σOf : alternatingGroup (Fin n) → C := fun b ↦ Classical.choose (hex_σ b)
    have hσOf : ∀ b : alternatingGroup (Fin n), (σOf b).1 x₀ = ψ₂ b x₀ :=
      fun b ↦ Classical.choose_spec (hex_σ b)
    let θ : alternatingGroup (Fin n) →* C :=
      { toFun := fun b ↦ (σOf b)⁻¹
        map_one' := by
          have h1 : σOf 1 = 1 := huniq_σ 1 (σOf 1) 1 (hσOf 1) (by simp)
          simp [h1]
        map_mul' := fun b₁ b₂ ↦ by
          have hmul : σOf (b₁ * b₂) = σOf b₂ * σOf b₁ := by
            refine huniq_σ (b₁ * b₂) (σOf (b₁ * b₂)) (σOf b₂ * σOf b₁) (hσOf (b₁ * b₂)) ?_
            have hcent := Subgroup.mem_centralizer_iff.mp (σOf b₂).2 (ψ₂ b₁) ⟨b₁, rfl⟩
            have happ := DFunLike.congr_fun hcent x₀
            change ψ₂ b₁ ((σOf b₂).1 x₀) = (σOf b₂).1 (ψ₂ b₁ x₀) at happ
            change (σOf b₂).1 ((σOf b₁).1 x₀) = ψ₂ (b₁ * b₂) x₀
            rw [hσOf b₁, ← happ, hσOf b₂, map_mul, Equiv.Perm.mul_apply]
          rw [hmul, mul_inv_rev] }
    have hker_top : θ.ker ≠ ⊤ := by
      intro htop
      have hb₀_mem : b₀ ∈ θ.ker := htop ▸ Subgroup.mem_top b₀
      have hσ_eq : σOf b₀ = 1 := inv_eq_one.mp (MonoidHom.mem_ker.mp hb₀_mem)
      have hfix0 : ψ₂ b₀ x₀ = x₀ := by
        rw [← hσOf b₀, hσ_eq]
        rfl
      exact hx (congrArg Subtype.val hfix0)
    have hθ_inj : Function.Injective θ :=
      (MonoidHom.ker_eq_bot_iff θ).mp
        ((MonoidHom.normal_ker θ).eq_bot_or_eq_top.resolve_right hker_top)
    have hcard_le := nat_card_le_of_injective θ hθ_inj
    have hNontrivN : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    rw [nat_card_alternatingGroup, Nat.card_fin] at hcard_le
    have h2n : 2 * n ≤ n.factorial / 2 := two_mul_le_factorial_div_two_of_five_le hn
    have hle_p : Nat.card O₂ ≤ p := by
      simpa using nat_card_le_of_injective (α := O₂) Subtype.val Subtype.val_injective
    have hNonemptyQ : Nonempty Q := ⟨⟦x₀⟧⟩
    have hQ1 : Nat.card Q = 1 := Nat.card_unique
    rw [hcard_prod, hQ1, one_mul] at hle_p
    omega

/-- For $m, n \ge 5$, the minimal permutation degree of $A_m \times A_n$ equals $m + n$. -/
theorem minPermDeg_alternatingGroup_prod {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) :
    minPermDeg (alternatingGroup (Fin m) × alternatingGroup (Fin n)) = m + n := by
  refine le_antisymm ?_ ?_
  · have hle := minPermDeg_le_card (alternatingProdPermHom m n)
      (alternatingProdPermHom_injective m n)
    simpa [Nat.card_sum] using hle
  · by_cases hmn : m ≤ n
    · exact le_minPermDeg_alternatingGroup_prod_of_le hm hn hmn
    · have hnm : n ≤ m := Nat.le_of_not_ge hmn
      rw [minPermDeg_congr (MulEquiv.prodComm
        (M := alternatingGroup (Fin m)) (N := alternatingGroup (Fin n))), add_comm]
      exact le_minPermDeg_alternatingGroup_prod_of_le hn hm hnm

/-- Concrete specialization of `PaperLib.Group.minPermDeg_alternatingGroup_prod`: the minimal
permutation degree of $A_8 \times A_{12}$ equals $20$. -/
theorem minPermDeg_alternatingGroup_fin_eight_prod_twelve :
    minPermDeg (alternatingGroup (Fin 8) × alternatingGroup (Fin 12)) = 20 :=
  minPermDeg_alternatingGroup_prod (by decide) (by decide)

end MinPermDeg

end PaperLib.Group

/-! ### 3. Realification, Conjugate Representations, and Realizability over ℝ -/

namespace PaperLib.Complex

/-- The **complex conjugate vector space** $\overline{V}$ of a complex vector space $V$, with the
same underlying additive commutative group and conjugate scalar action
$c \cdot \overline{v} = \overline{\overline{c} \cdot v}$. -/
@[ext]
structure Conjugate (V : Type*) where
  /-- Construct an element of $\overline{V}$ from an element of $V$. -/
  toConj ::
  /-- Extract the underlying element of $V$. -/
  ofConj : V

namespace Conjugate

section AddCommGroup

variable {V : Type*} [AddCommGroup V]

instance : AddCommGroup (Conjugate V) where
  zero := ⟨0⟩
  add x y := ⟨x.ofConj + y.ofConj⟩
  neg x := ⟨-x.ofConj⟩
  sub x y := ⟨x.ofConj - y.ofConj⟩
  nsmul n x := ⟨n • x.ofConj⟩
  zsmul z x := ⟨z • x.ofConj⟩
  zero_add x := Conjugate.ext (zero_add x.ofConj)
  add_zero x := Conjugate.ext (add_zero x.ofConj)
  add_assoc x y z := Conjugate.ext (add_assoc x.ofConj y.ofConj z.ofConj)
  neg_add_cancel x := Conjugate.ext (neg_add_cancel x.ofConj)
  add_comm x y := Conjugate.ext (add_comm x.ofConj y.ofConj)
  sub_eq_add_neg x y := Conjugate.ext (sub_eq_add_neg x.ofConj y.ofConj)
  nsmul_zero x := Conjugate.ext (zero_smul ℕ x.ofConj)
  nsmul_succ n x := Conjugate.ext (succ_nsmul x.ofConj n)
  zsmul_zero' x := Conjugate.ext (zero_smul ℤ x.ofConj)
  zsmul_succ' n x := by
    refine Conjugate.ext ?_
    change ((n.succ : ℕ) : ℤ) • x.ofConj = (n : ℤ) • x.ofConj + x.ofConj
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n x := by
    refine Conjugate.ext ?_
    change Int.negSucc n • x.ofConj = -(((n.succ : ℕ) : ℤ) • x.ofConj)
    rw [Int.negSucc_eq, neg_smul]
    rfl

@[simp]
theorem ofConj_zero : (0 : Conjugate V).ofConj = 0 := rfl

@[simp]
theorem ofConj_add (x y : Conjugate V) : (x + y).ofConj = x.ofConj + y.ofConj := rfl

@[simp]
theorem ofConj_neg (x : Conjugate V) : (-x).ofConj = -x.ofConj := rfl

@[simp]
theorem ofConj_sub (x y : Conjugate V) : (x - y).ofConj = x.ofConj - y.ofConj := rfl

@[simp]
theorem toConj_zero : toConj (0 : V) = 0 := rfl

@[simp]
theorem toConj_add (u v : V) : toConj (u + v) = toConj u + toConj v := rfl

@[simp]
theorem toConj_neg (u : V) : toConj (-u) = -toConj u := rfl

@[simp]
theorem toConj_sub (u v : V) : toConj (u - v) = toConj u - toConj v := rfl

end AddCommGroup

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

instance : Module ℂ (Conjugate V) where
  smul c x := ⟨(starRingEnd ℂ c) • x.ofConj⟩
  one_smul x :=
    Conjugate.ext
      ((congrFun (congrArg HSMul.hSMul (map_one (starRingEnd ℂ))) x.ofConj).trans
        (one_smul ℂ x.ofConj))
  mul_smul c d x :=
    Conjugate.ext
      ((congrFun (congrArg HSMul.hSMul (map_mul (starRingEnd ℂ) c d)) x.ofConj).trans
        (mul_smul _ _ x.ofConj))
  smul_zero c := Conjugate.ext (smul_zero ((starRingEnd ℂ) c))
  smul_add c x y := Conjugate.ext (smul_add ((starRingEnd ℂ) c) x.ofConj y.ofConj)
  add_smul c d x :=
    Conjugate.ext
      ((congrFun (congrArg HSMul.hSMul (map_add (starRingEnd ℂ) c d)) x.ofConj).trans
        (add_smul _ _ x.ofConj))
  zero_smul x :=
    Conjugate.ext
      ((congrFun (congrArg HSMul.hSMul (map_zero (starRingEnd ℂ))) x.ofConj).trans
        (zero_smul ℂ x.ofConj))

@[simp]
theorem ofConj_smul (c : ℂ) (x : Conjugate V) :
    (c • x).ofConj = (starRingEnd ℂ c) • x.ofConj := rfl

@[simp]
theorem toConj_smul (c : ℂ) (v : V) :
    toConj (c • v) = (starRingEnd ℂ c) • toConj v := by
  ext
  simp

private noncomputable def reprEquiv {ι : Type*} (b : Basis ι ℂ V) :
    Conjugate V ≃ₗ[ℂ] (ι →₀ ℂ) where
  toFun x := (b.repr x.ofConj).mapRange (starRingEnd ℂ) (map_zero _)
  invFun f := ⟨b.repr.symm (f.mapRange (starRingEnd ℂ) (map_zero _))⟩
  map_add' x y := by
    rw [ofConj_add, map_add, Finsupp.mapRange_add (map_add (starRingEnd ℂ))]
  map_smul' c x := by
    rw [ofConj_smul, map_smul]
    ext i
    simp
  left_inv x := by
    ext
    have h : ((b.repr x.ofConj).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
        (starRingEnd ℂ) (map_zero _) = b.repr x.ofConj := by
      ext i
      simp
    change b.repr.symm (((b.repr x.ofConj).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
      (starRingEnd ℂ) (map_zero _)) = x.ofConj
    rw [h, b.repr.symm_apply_apply]
  right_inv f := by
    ext i
    simp

/-- Transport a $\mathbb{C}$-basis of $V$ to a $\mathbb{C}$-basis of $\overline{V}$. -/
noncomputable def basis {ι : Type*} (b : Basis ι ℂ V) : Basis ι ℂ (Conjugate V) :=
  Basis.ofRepr (reprEquiv b)

@[simp]
theorem basis_apply {ι : Type*} (b : Basis ι ℂ V) (i : ι) :
    basis b i = toConj (b i) := by
  ext
  rw [basis, Basis.coe_ofRepr]
  simp [reprEquiv]

@[simp]
theorem basis_repr_apply {ι : Type*} (b : Basis ι ℂ V) (x : Conjugate V) (i : ι) :
    (basis b).repr x i = (starRingEnd ℂ) (b.repr x.ofConj i) := by
  simp [basis, reprEquiv]

instance [FiniteDimensional ℂ V] : FiniteDimensional ℂ (Conjugate V) :=
  (basis (Module.finBasis ℂ V)).finiteDimensional_of_finite

/-- The complex conjugate vector space $\overline{V}$ has the same complex dimension as $V$. -/
@[simp]
theorem finrank_eq [FiniteDimensional ℂ V] :
    Module.finrank ℂ (Conjugate V) = Module.finrank ℂ V := by
  rw [finrank_eq_card_basis (basis (Module.finBasis ℂ V)), Fintype.card_fin]

end Module

end Conjugate

end PaperLib.Complex

namespace PaperLib.Representation

private theorem prod_rep_apply {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    (ρ₁ : Representation k G V) (ρ₂ : Representation k G W) (g : G) (v : V) (w : W) :
    (ρ₁.prod ρ₂) g (v, w) = (ρ₁ g v, ρ₂ g w) :=
  rfl

section RealificationHelpers

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real dimension of a complex vector space $V$ is twice its complex dimension:
`Module.finrank ℝ V = 2 * Module.finrank ℂ V`. -/
theorem finrank_realification :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V :=
  finrank_real_of_complex V

private noncomputable def unconjugateBasis {ι : Type*}
    (b' : Basis ι ℂ (Complex.Conjugate V)) : Basis ι ℂ V :=
  Basis.ofRepr
    { toFun := fun v ↦ (b'.repr ⟨v⟩).mapRange (starRingEnd ℂ) (map_zero _)
      invFun := fun f ↦ (b'.repr.symm (f.mapRange (starRingEnd ℂ) (map_zero _))).ofConj
      map_add' := fun u v ↦ by
        have hadd : (⟨u + v⟩ : Complex.Conjugate V) = ⟨u⟩ + ⟨v⟩ := rfl
        rw [hadd, map_add, Finsupp.mapRange_add (map_add (starRingEnd ℂ))]
      map_smul' := fun c u ↦ by
        have hsmul : (⟨c • u⟩ : Complex.Conjugate V) = (starRingEnd ℂ c) • ⟨u⟩ := by
          ext; simp
        rw [hsmul, map_smul]
        ext i
        simp
      left_inv := fun v ↦ by
        have h : ((b'.repr ⟨v⟩).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
            (starRingEnd ℂ) (map_zero _) = b'.repr ⟨v⟩ := by
          ext i
          simp
        change (b'.repr.symm (((b'.repr ⟨v⟩).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
          (starRingEnd ℂ) (map_zero _))).ofConj = v
        rw [h, b'.repr.symm_apply_apply]
      right_inv := fun f ↦ by
        have heta : ∀ x : Complex.Conjugate V, (⟨x.ofConj⟩ : Complex.Conjugate V) = x :=
          fun ⟨_⟩ ↦ rfl
        ext i
        simp [heta] }

private noncomputable def realificationBaseChangeLinearMap :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (V × Complex.Conjugate V) :=
  let c : V →ₗ[ℝ] (V × Complex.Conjugate V) :=
    { toFun := fun v ↦ (v, ⟨v⟩)
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun r v ↦ by
        refine Prod.ext rfl (Complex.Conjugate.ext ?_)
        change (r : ℂ) • v = (starRingEnd ℂ (r : ℂ)) • v
        simp }
  c.liftBaseChange ℂ

@[simp]
private theorem realificationBaseChangeLinearMap_tmul (z : ℂ) (v : V) :
    (realificationBaseChangeLinearMap : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (V × Complex.Conjugate V))
      (z ⊗ₜ[ℝ] v) = (z • v, ⟨(starRingEnd ℂ z) • v⟩) := by
  simp [realificationBaseChangeLinearMap, LinearMap.liftBaseChange_tmul, Prod.smul_mk]

private noncomputable def realificationBaseChangeInvFun :
    (V × Complex.Conjugate V) → (ℂ ⊗[ℝ] V)
  | (v₁, x₂) =>
    (2⁻¹ : ℂ) • (1 ⊗ₜ[ℝ] v₁ - _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • v₁)) +
      (2⁻¹ : ℂ) • (1 ⊗ₜ[ℝ] x₂.ofConj + _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x₂.ofConj))

private theorem realificationBaseChange_left_inv (u : ℂ ⊗[ℝ] V) :
    realificationBaseChangeInvFun (realificationBaseChangeLinearMap u) = u := by
  obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
  have hconjI : (starRingEnd ℂ) _root_.Complex.I = -_root_.Complex.I := _root_.Complex.conj_I
  rw [map_add, realificationBaseChangeLinearMap_tmul, realificationBaseChangeLinearMap_tmul,
    one_smul, map_one, one_smul, hconjI, Prod.mk_add_mk]
  dsimp [realificationBaseChangeInvFun]
  have hI1 : _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • (x + _root_.Complex.I • y)) =
      _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x) - _root_.Complex.I ⊗ₜ[ℝ] y := by
    rw [smul_add, smul_smul, _root_.Complex.I_mul_I, neg_one_smul, TensorProduct.tmul_add,
      TensorProduct.tmul_neg, sub_eq_add_neg]
  have hI2 : _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • (x + (-_root_.Complex.I) • y)) =
      _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x) + _root_.Complex.I ⊗ₜ[ℝ] y := by
    rw [smul_add, neg_smul, smul_neg, smul_smul, _root_.Complex.I_mul_I, neg_one_smul, neg_neg,
      TensorProduct.tmul_add]
  rw [hI1, hI2, TensorProduct.tmul_add, TensorProduct.tmul_add]
  have h1 : (1 ⊗ₜ[ℝ] x + 1 ⊗ₜ[ℝ] (_root_.Complex.I • y) -
      (_root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x) - _root_.Complex.I ⊗ₜ[ℝ] y)) +
      (1 ⊗ₜ[ℝ] x + 1 ⊗ₜ[ℝ] ((-_root_.Complex.I) • y) +
      (_root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x) + _root_.Complex.I ⊗ₜ[ℝ] y)) =
      (2 : ℂ) • (1 ⊗ₜ[ℝ] x) + (2 : ℂ) • (_root_.Complex.I ⊗ₜ[ℝ] y) := by
    rw [neg_smul, TensorProduct.tmul_neg, two_smul, two_smul]
    abel
  rw [← smul_add, h1, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, one_smul]

private theorem realificationBaseChange_right_inv (p : V × Complex.Conjugate V) :
    realificationBaseChangeLinearMap (realificationBaseChangeInvFun p) = p := by
  rcases p with ⟨v₁, ⟨v₂⟩⟩
  dsimp [realificationBaseChangeInvFun]
  rw [map_add, map_smul, map_smul, map_sub, map_add,
    realificationBaseChangeLinearMap_tmul, realificationBaseChangeLinearMap_tmul,
    realificationBaseChangeLinearMap_tmul, realificationBaseChangeLinearMap_tmul]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, one_smul, smul_smul,
      _root_.Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_neg_cancel, smul_zero, add_zero,
      ← two_smul ℂ v₁, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Complex.Conjugate.ofConj_add,
      Complex.Conjugate.ofConj_smul, map_inv₀, map_ofNat, map_one, _root_.Complex.conj_I, one_smul,
      smul_smul, neg_mul, _root_.Complex.I_mul_I, neg_neg, sub_self, smul_zero, zero_add,
      ← two_smul ℂ v₂, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

end RealificationHelpers

section RealificationAndConjugate

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]

/-- The **realification** of a complex representation $\rho$ of $G$ on $V$: the real
representation `ρ.restrictScalars ℝ` obtained by restricting scalars from $\mathbb{C}$ to
$\mathbb{R}$. -/
@[expose]
def realification (ρ : Representation ℂ G V) : Representation ℝ G V :=
  ρ.restrictScalars ℝ

/-- Definitional unfolding of `PaperLib.Representation.realification`. -/
theorem realification_def (ρ : Representation ℂ G V) :
    realification ρ = ρ.restrictScalars ℝ :=
  rfl

/-- Evaluation of `PaperLib.Representation.realification ρ` agrees with $\rho$ on vectors. -/
@[simp]
theorem realification_apply (ρ : Representation ℂ G V) (g : G) (v : V) :
    realification ρ g v = ρ g v :=
  _root_.Representation.restrictScalars_apply (R := ℝ) ρ g v

/-- The **complex conjugate representation** $\overline{\rho}$ of a complex representation $\rho$
of $G$ on $V$, acting on `PaperLib.Complex.Conjugate V` via
$\overline{\rho}(g)(\overline{v}) = \overline{\rho(g)v}$. -/
@[expose]
def conjugate (ρ : Representation ℂ G V) : Representation ℂ G (Complex.Conjugate V) where
  toFun g :=
    { toFun := fun x ↦ ⟨ρ g x.ofConj⟩
      map_add' := fun x y ↦ Complex.Conjugate.ext ((ρ g).map_add x.ofConj y.ofConj)
      map_smul' := fun c x ↦ Complex.Conjugate.ext ((ρ g).map_smul ((starRingEnd ℂ) c) x.ofConj) }
  map_one' :=
    LinearMap.ext fun x ↦ Complex.Conjugate.ext (LinearMap.congr_fun (map_one ρ) x.ofConj)
  map_mul' g h :=
    LinearMap.ext fun x ↦ Complex.Conjugate.ext (LinearMap.congr_fun (map_mul ρ g h) x.ofConj)

/-- Definitional unfolding of `PaperLib.Representation.conjugate`. -/
theorem conjugate_def (ρ : Representation ℂ G V) :
    conjugate ρ =
      { toFun := fun g ↦
          { toFun := fun x ↦ ⟨ρ g x.ofConj⟩
            map_add' := fun x y ↦ Complex.Conjugate.ext ((ρ g).map_add x.ofConj y.ofConj)
            map_smul' := fun c x ↦
              Complex.Conjugate.ext ((ρ g).map_smul ((starRingEnd ℂ) c) x.ofConj) }
        map_one' :=
          LinearMap.ext fun x ↦ Complex.Conjugate.ext (LinearMap.congr_fun (map_one ρ) x.ofConj)
        map_mul' := fun g h ↦
          LinearMap.ext fun x ↦
            Complex.Conjugate.ext (LinearMap.congr_fun (map_mul ρ g h) x.ofConj) } :=
  rfl

/-- Evaluation of `PaperLib.Representation.conjugate ρ` on elements of
`PaperLib.Complex.Conjugate V`. -/
@[simp]
theorem conjugate_apply (ρ : Representation ℂ G V) (g : G) (x : Complex.Conjugate V) :
    conjugate ρ g x = ⟨ρ g x.ofConj⟩ :=
  rfl

/-- The character of the complex conjugate representation $\overline{\rho}$ is the complex
conjugate of the character of $\rho$. -/
@[simp]
theorem character_conjugate (ρ : Representation ℂ G V) (g : G) :
    (conjugate ρ).character g = (starRingEnd ℂ) (ρ.character g) := by
  classical
  simp only [_root_.Representation.character]
  by_cases H : ∃ s : Finset V, Nonempty (Basis s ℂ V)
  · obtain ⟨s, ⟨b⟩⟩ := H
    let b' := Complex.Conjugate.basis b
    rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    have hdiag : ∀ i : s,
        (b'.repr ((conjugate ρ g) (b' i))) i =
          (starRingEnd ℂ) ((b.repr ((ρ g) (b i))) i) := by
      intro i
      rw [Complex.Conjugate.basis_apply, conjugate_apply, Complex.Conjugate.basis_repr_apply]
    simp_rw [hdiag]
    exact (map_sum (starRingEnd ℂ) (fun i : s ↦ (b.repr ((ρ g) (b i))) i) Finset.univ).symm
  · have H' : ¬ ∃ s' : Finset (Complex.Conjugate V),
        Nonempty (Basis s' ℂ (Complex.Conjugate V)) := by
      rintro ⟨s', ⟨b'⟩⟩
      let e : s'.image Complex.Conjugate.ofConj ≃ s' :=
        { toFun := fun y ↦ ⟨⟨y.1⟩, by
            obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
            have hxeq : x = ⟨y.1⟩ := by ext; exact hxy
            rwa [← hxeq]⟩
          invFun := fun x ↦ ⟨x.1.ofConj, Finset.mem_image_of_mem _ x.2⟩
          left_inv := fun y ↦ by ext; rfl
          right_inv := fun x ↦ by ext; rfl }
      exact H ⟨s'.image Complex.Conjugate.ofConj, ⟨(unconjugateBasis b').reindex e.symm⟩⟩
    rw [LinearMap.trace, dite_eq_right H', LinearMap.trace, dite_eq_right H,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Complexification of realification**: for any complex representation $\rho$ of $G$ on $V$,
the complexification $\mathbb{C} \otimes_{\mathbb{R}} V_{\mathbb{R}}$ is isomorphic as a
complex representation to the direct sum $\rho \times \overline{\rho}$. -/
noncomputable def baseChangeRealificationEquiv (ρ : Representation ℂ G V) :
    (_root_.Representation.baseChange ℂ (realification ρ)).Equiv (ρ.prod (conjugate ρ)) :=
  _root_.Representation.Equiv.mk
    { toLinearMap := realificationBaseChangeLinearMap
      invFun := realificationBaseChangeInvFun
      left_inv := realificationBaseChange_left_inv
      right_inv := realificationBaseChange_right_inv }
    fun g ↦ LinearMap.ext fun u ↦ by
      obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
      change realificationBaseChangeLinearMap
          (((_root_.Representation.baseChange ℂ (realification ρ)) g)
            (1 ⊗ₜ[ℝ] x + _root_.Complex.I ⊗ₜ[ℝ] y)) =
        ((ρ.prod (conjugate ρ)) g)
          (realificationBaseChangeLinearMap (1 ⊗ₜ[ℝ] x + _root_.Complex.I ⊗ₜ[ℝ] y))
      simp_rw [map_add, _root_.Representation.baseChange_apply, LinearMap.baseChange_tmul,
        realification_apply, realificationBaseChangeLinearMap_tmul, prod_rep_apply,
        Prod.mk_add_mk]
      refine Prod.ext (by simp [map_smul]) (Complex.Conjugate.ext ?_)
      simp only [conjugate_apply, Complex.Conjugate.ofConj_add, one_smul, map_one,
        _root_.Complex.conj_I, neg_smul, map_neg, map_smul]

/-- Evaluation of `PaperLib.Representation.baseChangeRealificationEquiv` on a pure tensor
$z \otimes_{\mathbb{R}} v$. -/
@[simp]
theorem baseChangeRealificationEquiv_tmul (ρ : Representation ℂ G V) (z : ℂ) (v : V) :
    baseChangeRealificationEquiv ρ (z ⊗ₜ[ℝ] v) = (z • v, ⟨(starRingEnd ℂ z) • v⟩) :=
  realificationBaseChangeLinearMap_tmul z v

/-- Evaluation of the inverse of `PaperLib.Representation.baseChangeRealificationEquiv`. -/
@[simp]
theorem baseChangeRealificationEquiv_symm_apply (ρ : Representation ℂ G V)
    (v₁ : V) (x₂ : Complex.Conjugate V) :
    (baseChangeRealificationEquiv ρ).symm (v₁, x₂) =
      (2⁻¹ : ℂ) • (1 ⊗ₜ[ℝ] v₁ - _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • v₁)) +
        (2⁻¹ : ℂ) • (1 ⊗ₜ[ℝ] x₂.ofConj + _root_.Complex.I ⊗ₜ[ℝ] (_root_.Complex.I • x₂.ofConj)) :=
  (rfl)

/-- If a complex representation $\rho$ is realizable over $\mathbb{R}$, then every character value
$\chi_\rho(g)$ is fixed by complex conjugation. -/
theorem IsRealizableOverReal.conj_character {ρ : Representation ℂ G V}
    (h : ρ.IsRealizableOverReal) (g : G) :
    (starRingEnd ℂ) (ρ.character g) = ρ.character g := by
  rw [_root_.Representation.isRealizableOverReal_iff] at h
  obtain ⟨σ, hσ⟩ := h
  exact hσ.conj_char g

/-- If a complex representation $\rho$ is realizable over $\mathbb{R}$, then its conjugate
representation $\overline{\rho}$ has the same character as $\rho$. -/
theorem IsRealizableOverReal.conjugate_character {ρ : Representation ℂ G V}
    (h : ρ.IsRealizableOverReal) :
    (conjugate ρ).character = ρ.character :=
  funext fun g ↦ (character_conjugate ρ g).trans (IsRealizableOverReal.conj_character h g)

/-- If $\overline{\chi_\rho(g)} \neq \chi_\rho(g)$ for some $g \in G$, then $\rho$ is not
realizable over $\mathbb{R}$. -/
theorem not_isRealizableOverReal_of_conj_character_ne {ρ : Representation ℂ G V} {g : G}
    (hg : (starRingEnd ℂ) (ρ.character g) ≠ ρ.character g) :
    ¬ ρ.IsRealizableOverReal :=
  fun h ↦ hg (IsRealizableOverReal.conj_character h g)

/-- If the character of $\overline{\rho}$ differs from the character of $\rho$, then $\rho$ is
not realizable over $\mathbb{R}$. -/
theorem not_isRealizableOverReal_of_conjugate_character_ne {ρ : Representation ℂ G V}
    (h : (conjugate ρ).character ≠ ρ.character) :
    ¬ ρ.IsRealizableOverReal := by
  have hex : ∃ g : G, (starRingEnd ℂ) (ρ.character g) ≠ ρ.character g := by
    by_contra! hall
    exact h (funext fun g ↦ (character_conjugate ρ g).trans (hall g))
  obtain ⟨g, hg⟩ := hex
  exact not_isRealizableOverReal_of_conj_character_ne hg

end RealificationAndConjugate

/-! ### 4. Concrete Cyclic Witnesses -/

section ConcreteWitnesses

/-- The $1$-dimensional complex representation $g \mapsto i^g$ of
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on $\mathrm{Fin}\,1 \to \mathbb{C}$. -/
def zmodFourCharRep :
    Representation ℂ (Multiplicative (ZMod 4)) (Fin 1 → ℂ) where
  toFun g :=
    { toFun := fun v i ↦ _root_.Complex.I ^ (Multiplicative.toAdd g).val * v i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by
    ext v i
    simp only [toAdd_mul, ZMod.val_add, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hpow :
        _root_.Complex.I ^ (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % 4) =
          _root_.Complex.I ^ (Multiplicative.toAdd g₁).val *
            _root_.Complex.I ^ (Multiplicative.toAdd g₂).val := by
      have hdiv := Nat.div_add_mod ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) 4
      have hI4 : (_root_.Complex.I : ℂ) ^ 4 = 1 := by norm_num
      calc
        _root_.Complex.I ^
            (((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % 4)
            = _root_.Complex.I ^ (4 * (((Multiplicative.toAdd g₁).val +
                (Multiplicative.toAdd g₂).val) / 4)) *
              _root_.Complex.I ^ (((Multiplicative.toAdd g₁).val +
                (Multiplicative.toAdd g₂).val) % 4) := by
              rw [pow_mul, hI4, one_pow, one_mul]
        _ = _root_.Complex.I ^ (4 * (((Multiplicative.toAdd g₁).val +
                (Multiplicative.toAdd g₂).val) / 4) +
              ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % 4) :=
              (pow_add _ _ _).symm
        _ = _root_.Complex.I ^
              ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) := by
              rw [hdiv]
        _ = _root_.Complex.I ^ (Multiplicative.toAdd g₁).val *
              _root_.Complex.I ^ (Multiplicative.toAdd g₂).val := pow_add _ _ _
    rw [hpow, mul_assoc]

private theorem zmodFourCharRep_injective : Function.Injective zmodFourCharRep := by
  intro g₁ g₂ h
  have h1 := congrArg (fun f : Fin 1 → ℂ ↦ f 0) (DFunLike.congr_fun h (fun _ ↦ 1))
  change _root_.Complex.I ^ (Multiplicative.toAdd g₁).val * 1 =
    _root_.Complex.I ^ (Multiplicative.toAdd g₂).val * 1 at h1
  rw [mul_one, mul_one] at h1
  have ha : (Multiplicative.toAdd g₁).val < 4 := ZMod.val_lt _
  have hb : (Multiplicative.toAdd g₂).val < 4 := ZMod.val_lt _
  have hval_eq : (Multiplicative.toAdd g₁).val = (Multiplicative.toAdd g₂).val := by
    interval_cases h1v : (Multiplicative.toAdd g₁).val <;>
      interval_cases h2v : (Multiplicative.toAdd g₂).val <;>
      simp_all [_root_.Complex.ext_iff] <;>
      norm_num at h1
  exact Multiplicative.toAdd.injective (ZMod.val_injective 4 hval_eq)

/-- The faithful $1$-dimensional complex representation $g \mapsto i^g$ of
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is not realizable over $\mathbb{R}$, detected
by `PaperLib.Representation.not_isRealizableOverReal_of_conj_character_ne`. -/
theorem not_isRealizableOverReal_zmodFourCharRep :
    ¬ zmodFourCharRep.IsRealizableOverReal := by
  refine not_isRealizableOverReal_of_conj_character_ne (g := Multiplicative.ofAdd 1) ?_
  have hchar : zmodFourCharRep.character (Multiplicative.ofAdd 1) = _root_.Complex.I := by
    rw [_root_.Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1))]
    have hval : (1 : ZMod 4).val = 1 := rfl
    simp [zmodFourCharRep, Matrix.trace, hval]
  rw [hchar, _root_.Complex.conj_I]
  exact _root_.Complex.ext_iff.not.mpr (by norm_num)

/-- Over $\mathbb{C}$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ has
minimal faithful representation dimension $1$. -/
theorem minFaithfulDim_complex_zmod_four :
    minFaithfulDim ℂ (Multiplicative (ZMod 4)) = 1 := by
  refine le_antisymm (Nat.sInf_le ⟨zmodFourCharRep, zmodFourCharRep_injective⟩) ?_
  have hNontriv : Nontrivial (Multiplicative (ZMod 4)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact minFaithfulDim_pos_of_nontrivial ℂ (Multiplicative (ZMod 4))

private theorem fin_one_real_rep_sq_eq {G : Type*} [Group G]
    (σ : Representation ℝ G (Fin 1 → ℝ)) (g : G) :
    σ (g ^ 2) (fun _ ↦ 1) 0 = (σ g (fun _ ↦ 1) 0) * (σ g (fun _ ↦ 1) 0) := by
  rw [pow_two, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hlin : σ g (fun _ ↦ 1) = (σ g (fun _ ↦ 1) 0) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i
    simp
  rw [hlin, map_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_one]

/-- Over $\mathbb{R}$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ has
minimal faithful representation dimension $2$, saturating
`PaperLib.Representation.minFaithfulDim_real_le_two_mul_complex`. -/
theorem minFaithfulDim_real_zmod_four :
    minFaithfulDim ℝ (Multiplicative (ZMod 4)) = 2 := by
  refine le_antisymm ?_ ?_
  · calc
      minFaithfulDim ℝ (Multiplicative (ZMod 4))
          ≤ 2 * minFaithfulDim ℂ (Multiplicative (ZMod 4)) :=
            minFaithfulDim_real_le_two_mul_complex _
      _ = 2 := by rw [minFaithfulDim_complex_zmod_four]
  · obtain ⟨σ, hσ⟩ := exists_faithful_rep_minFaithfulDim ℝ (Multiplicative (ZMod 4))
    by_contra! hlt
    have hNontriv : Nontrivial (Multiplicative (ZMod 4)) :=
      ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
    have hpos : 0 < minFaithfulDim ℝ (Multiplicative (ZMod 4)) :=
      minFaithfulDim_pos_of_nontrivial ℝ (Multiplicative (ZMod 4))
    generalize hd : minFaithfulDim ℝ (Multiplicative (ZMod 4)) = d at σ hσ hlt hpos
    have hd1 : d = 1 := by omega
    subst hd1
    let g₁ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    let g₂ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    have hg1_pow2 : g₁ ^ 2 = g₂ := by decide
    have hg2_pow2 : g₂ ^ 2 = 1 := by decide
    set r : ℝ := σ g₂ (fun _ ↦ 1) 0
    have hr_sq : r ^ 2 = 1 := by
      have hpow : σ (g₂ ^ 2) (fun _ ↦ 1) 0 = (1 : ℝ) := by
        rw [hg2_pow2, map_one]
        rfl
      have hmul := fin_one_real_rep_sq_eq σ g₂
      nlinarith
    have hr1 : r = 1 := by
      have hmul := fin_one_real_rep_sq_eq σ g₁
      rw [hg1_pow2] at hmul
      nlinarith [sq_nonneg (σ g₁ (fun _ ↦ 1) 0)]
    have hσg2 : σ g₂ = 1 := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      fin_cases i
      have hv : v = (v 0) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext j
        fin_cases j
        simp
      rw [hv, map_smul, Pi.smul_apply, smul_eq_mul]
      change v 0 * r = v 0 * 1
      rw [hr1]
    have hg2_eq1 : g₂ = 1 := hσ (hσg2.trans (map_one σ).symm)
    have hne : g₂ ≠ 1 := by decide
    exact hne hg2_eq1

end ConcreteWitnesses

end PaperLib.Representation

namespace PaperLib.Group

/-- The minimal permutation degree of $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ equals $4$.
-/
theorem minPermDeg_zmod_four :
    minPermDeg (Multiplicative (ZMod 4)) = 4 := by
  refine le_antisymm ?_ ?_
  · have hle := minPermDeg_le_card (MulAction.toPermHom (Multiplicative (ZMod 4))
      (Multiplicative (ZMod 4))) (MulAction.toPerm_injective)
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using hle
  · obtain ⟨φ, hφ⟩ := exists_injective_perm_minPermDeg (Multiplicative (ZMod 4))
    have hdvd : Nat.card (Multiplicative (ZMod 4)) ∣
        Nat.card (Equiv.Perm (Fin (minPermDeg (Multiplicative (ZMod 4))))) :=
      Subgroup.card_dvd_of_injective φ hφ
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin] at hdvd
    by_contra! hlt
    have hle3 : minPermDeg (Multiplicative (ZMod 4)) ≤ 3 := by omega
    have hfact_le : (minPermDeg (Multiplicative (ZMod 4))).factorial ∣ 6 :=
      Nat.dvd_trans (Nat.factorial_dvd_factorial hle3) (by decide)
    exact absurd (Nat.dvd_trans hdvd hfact_le) (by decide)

end PaperLib.Group
