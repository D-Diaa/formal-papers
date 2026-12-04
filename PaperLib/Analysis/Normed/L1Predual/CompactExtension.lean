module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.LocallyConvex.Separation
public import PaperLib.Analysis.Normed.L1Predual.FourBall
public import PaperLib.Analysis.Normed.L1Predual.CompactExtensionCore1

@[expose] public section

namespace PaperLib.Analysis.Normed.L1Predual.CompactExtension

open scoped Topology ENNReal
open Metric Set Filter

universe u

/-!
# Compact Operator Extension Property and Finite-Dimensional Almost-Isometric Extensions

This module develops the compact-operator extension theory for real Banach spaces:

1. **Ball intersection properties**: the almost $(n, 2)$-ball intersection property, its
   equivalence with the open-ball intersection property and with the dual Hahn-Banach
   inequality, and its equivalence with the exact $(n, 2)$-ball intersection property in
   finite-dimensional spaces.
2. **Finite-dimensional $\ell_\infty^n$-subspace approximation**: spaces in which every
   finite-dimensional subspace lies inside a finite-dimensional $(1 + \varepsilon)$-isomorphic
   copy of $\ell_\infty^n$ satisfy the compact operator extension property into $X$ (via
   finite-rank $(1 + \delta)$-projections and a norm-convergent telescoping series) as well as
   the almost $(n, 2)$-ball intersection property for all $n$.
3. **Finite-dimensional extension vs. ball intersection**: a real normed space has the
   $(1 + \varepsilon)$-extension property for operators from finite-dimensional subspaces into
   $X$ if and only if it has the almost $(n, 2)$-ball intersection property for every $n$.
4. **Metric compact operator extension from $X$**: every space with the finite-dimensional
   extension property into $X$ admits a norm-preserving compact extension for every compact
   operator from $X$ into any Banach space $W$, constructed via local complementation, a
   Banach-Alaoglu dual extension operator, and a Gantmacher compactness argument.
-/

/-! ### Section 1: Almost Ball Intersection Property and Characterizations -/

/-! ### Section 5: Metric Compact Operator Extension From `X` via Local Complementation -/

/-- If `X` has the finite-dimensional extension property into `X`, then `X` is `(1 + ε)`-locally
complemented in every ambient normed space `Z`. -/
lemma exists_local_retraction_of_hasFiniteDimExtensionInto {X Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hX : HasFiniteDimExtensionInto X) (ι : X →ₗᵢ[ℝ] Z)
    (M : Submodule ℝ Z) [FiniteDimensional ℝ M] {ε : ℝ} (hε : 0 < ε) :
    ∃ R : M →L[ℝ] X, ‖R‖ ≤ 1 + ε ∧ ∀ (x : X) (hx : ι x ∈ M), R ⟨ι x, hx⟩ = x := by
  let Y : Submodule ℝ M := (LinearMap.range ι.toLinearMap).comap M.subtype
  let toFun : Y → X := fun y ↦ Classical.choose y.2
  have htoFun : ∀ y : Y, ι (toFun y) = (y : Z) := fun y ↦ Classical.choose_spec y.2
  let Tlin : Y →ₗ[ℝ] X :=
    { toFun := toFun
      map_add' := fun y₁ y₂ ↦ ι.injective <| by
        rw [map_add, htoFun, htoFun, htoFun]
        rfl
      map_smul' := fun c y ↦ ι.injective <| by
        rw [map_smul, htoFun, htoFun]
        rfl }
  have hTlin_norm : ∀ y : Y, ‖Tlin y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    change ‖toFun y‖ ≤ 1 * ‖y‖
    rw [one_mul, ← ι.norm_map (toFun y), htoFun y]
    exact le_rfl
  let T : Y →L[ℝ] X := Tlin.mkContinuous 1 hTlin_norm
  have hT_norm : ‖T‖ ≤ 1 := Tlin.mkContinuous_norm_le zero_le_one hTlin_norm
  obtain ⟨R, hR_ext, hR_norm⟩ := hX M Y T ε hε
  refine ⟨R, ?_, ?_⟩
  · calc
      ‖R‖ ≤ (1 + ε) * ‖T‖ := hR_norm
      _ ≤ (1 + ε) * 1 := by gcongr
      _ = 1 + ε := mul_one _
  · intro x hx
    let y : Y := ⟨⟨ι x, hx⟩, ⟨x, rfl⟩⟩
    have hTy : T y = x := ι.injective (htoFun y)
    simpa [y, hTy] using hR_ext y

/-- If `X` has the finite-dimensional extension property into `X`, then every isometric embedding
`ι : X →ₗᵢ[ℝ] Z` admits a contractive linear dual extension operator
`S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z` satisfying `S f (ι x) = f x`. -/
lemma exists_dual_extension_operator_of_hasFiniteDimExtensionInto {X Z : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hX : HasFiniteDimExtensionInto X) (ι : X →ₗᵢ[ℝ] Z) :
    ∃ S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z,
      ‖S‖ ≤ 1 ∧ ∀ (f : StrongDual ℝ X) (x : X), S f (ι x) = f x := by
  classical
  let K : Set (StrongDual ℝ X → Z → ℝ) :=
    Set.pi univ fun f ↦ Set.pi univ fun z ↦ Icc (-(2 * ‖f‖ * ‖z‖)) (2 * ‖f‖ * ‖z‖)
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let I := { p : Submodule ℝ Z × ℝ // FiniteDimensional ℝ p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 }
  let A : I → Set (StrongDual ℝ X → Z → ℝ) := fun i ↦
    K ∩
    (⋂ (f : StrongDual ℝ X) (z₁ : Z) (_ : z₁ ∈ i.1.1) (z₂ : Z) (_ : z₂ ∈ i.1.1),
      { Φ | Φ f (z₁ + z₂) = Φ f z₁ + Φ f z₂ }) ∩
    (⋂ (f : StrongDual ℝ X) (c : ℝ) (z : Z) (_ : z ∈ i.1.1),
      { Φ | Φ f (c • z) = c * Φ f z }) ∩
    (⋂ (f₁ : StrongDual ℝ X) (f₂ : StrongDual ℝ X) (z : Z) (_ : z ∈ i.1.1),
      { Φ | Φ (f₁ + f₂) z = Φ f₁ z + Φ f₂ z }) ∩
    (⋂ (c : ℝ) (f : StrongDual ℝ X) (z : Z) (_ : z ∈ i.1.1),
      { Φ | Φ (c • f) z = c * Φ f z }) ∩
    (⋂ (f : StrongDual ℝ X) (z : Z) (_ : z ∈ i.1.1),
      { Φ | |Φ f z| ≤ (1 + i.1.2) * ‖f‖ * ‖z‖ }) ∩
    (⋂ (f : StrongDual ℝ X) (x : X) (_ : ι x ∈ i.1.1),
      { Φ | Φ f (ι x) = f x })
  have heval : ∀ (f : StrongDual ℝ X) (z : Z),
      Continuous (fun Φ : StrongDual ℝ X → Z → ℝ ↦ Φ f z) :=
    fun f z ↦ (continuous_apply z).comp (continuous_apply f)
  have hA_closed : ∀ i : I, IsClosed (A i) := fun i ↦ by
    refine (((((hK.isClosed.inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun z₁ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun z₂ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (heval f (z₁ + z₂)) ((heval f z₁).add (heval f z₂))
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun c ↦ isClosed_iInter fun z ↦
        isClosed_iInter fun _ ↦
        isClosed_eq (heval f (c • z)) (continuous_const.mul (heval f z))
    · exact isClosed_iInter fun f₁ ↦ isClosed_iInter fun f₂ ↦ isClosed_iInter fun z ↦
        isClosed_iInter fun _ ↦
        isClosed_eq (heval (f₁ + f₂) z) ((heval f₁ z).add (heval f₂ z))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun f ↦ isClosed_iInter fun z ↦
        isClosed_iInter fun _ ↦
        isClosed_eq (heval (c • f) z) (continuous_const.mul (heval f z))
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_abs.comp (heval f z)) continuous_const
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_eq (heval f (ι x)) continuous_const
  have hA_sub : ∀ i : I, A i ⊆ K := fun i Φ hΦ ↦ hΦ.1.1.1.1.1.1
  have hA_compact : ∀ i : I, IsCompact (A i) := fun i ↦
    hK.of_isClosed_subset (hA_closed i) (hA_sub i)
  have hA_nonempty : ∀ i : I, (A i).Nonempty := by
    rintro ⟨⟨M, ε⟩, hM, hε_pos, hε_le⟩
    let : FiniteDimensional ℝ M := hM
    obtain ⟨R, hR_norm, hR_eq⟩ :=
      exists_local_retraction_of_hasFiniteDimExtensionInto hX ι M hε_pos
    let Φ : StrongDual ℝ X → Z → ℝ := fun f z ↦
      if hz : z ∈ M then f (R ⟨z, hz⟩) else 0
    refine ⟨Φ, ?_⟩
    have hΦ_bound : ∀ (f : StrongDual ℝ X) (z : Z) (hz : z ∈ M),
        |Φ f z| ≤ (1 + ε) * ‖f‖ * ‖z‖ := by
      intro f z hz
      simp only [Φ, dite_eq_left hz]
      calc |f (R ⟨z, hz⟩)|
          = ‖f (R ⟨z, hz⟩)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖R ⟨z, hz⟩‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖R‖ * ‖(⟨z, hz⟩ : M)‖) := by
            gcongr; exact R.le_opNorm _
        _ ≤ ‖f‖ * ((1 + ε) * ‖z‖) := by
            gcongr; exact le_rfl
        _ = (1 + ε) * ‖f‖ * ‖z‖ := by ring
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro f _ z _
      by_cases hz : z ∈ M
      · have h1 := hΦ_bound f z hz
        have h2 : (1 + ε) * ‖f‖ * ‖z‖ ≤ 2 * ‖f‖ * ‖z‖ := by
          have : 0 ≤ ‖f‖ * ‖z‖ := by positivity
          nlinarith
        exact abs_le.1 (h1.trans h2)
      · simp only [Φ, dite_eq_right hz, mem_Icc]
        have : 0 ≤ 2 * ‖f‖ * ‖z‖ := by positivity
        constructor <;> linarith
    · simp only [mem_iInter, mem_ofPred_eq]
      intro f z₁ hz₁ z₂ hz₂
      have h12 : z₁ + z₂ ∈ M := M.add_mem hz₁ hz₂
      simp only [Φ, dite_eq_left hz₁, dite_eq_left hz₂, dite_eq_left h12]
      have : (⟨z₁ + z₂, h12⟩ : M) = ⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩ := rfl
      rw [this, map_add, map_add]
    · simp only [mem_iInter, mem_ofPred_eq]
      intro f c z hz
      have hcz : c • z ∈ M := M.smul_mem c hz
      simp only [Φ, dite_eq_left hz, dite_eq_left hcz]
      have : (⟨c • z, hcz⟩ : M) = c • ⟨z, hz⟩ := rfl
      rw [this, map_smul, map_smul, smul_eq_mul]
    · simp only [mem_iInter, mem_ofPred_eq]
      intro f₁ f₂ z hz
      simp only [Φ, dite_eq_left hz, add_apply]
    · simp only [mem_iInter, mem_ofPred_eq]
      intro c f z hz
      simp only [Φ, dite_eq_left hz, smul_apply, smul_eq_mul]
    · simp only [mem_iInter, mem_ofPred_eq]
      exact hΦ_bound
    · simp only [mem_iInter, mem_ofPred_eq]
      intro f x hx
      simp only [Φ, dite_eq_left hx, hR_eq x hx]
  have hA_dir : Directed (· ⊇ ·) A := by
    rintro ⟨⟨M₁, ε₁⟩, hM₁, hε₁_pos, hε₁_le⟩ ⟨⟨M₂, ε₂⟩, hM₂, hε₂_pos, hε₂_le⟩
    let : FiniteDimensional ℝ M₁ := hM₁
    let : FiniteDimensional ℝ M₂ := hM₂
    refine ⟨⟨(M₁ ⊔ M₂, min ε₁ ε₂), inferInstance, lt_min hε₁_pos hε₂_pos,
      (min_le_left _ _).trans hε₁_le⟩, ?_, ?_⟩
    · intro Φ hΦ
      simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hΦ ⊢
      refine ⟨⟨⟨⟨⟨⟨hΦ.1.1.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro f z₁ hz₁ z₂ hz₂
        exact hΦ.1.1.1.1.1.2 f z₁ (Submodule.mem_sup_left hz₁) z₂ (Submodule.mem_sup_left hz₂)
      · intro f c z hz
        exact hΦ.1.1.1.1.2 f c z (Submodule.mem_sup_left hz)
      · intro f₁ f₂ z hz
        exact hΦ.1.1.1.2 f₁ f₂ z (Submodule.mem_sup_left hz)
      · intro c f z hz
        exact hΦ.1.1.2 c f z (Submodule.mem_sup_left hz)
      · intro f z hz
        have hle := hΦ.1.2 f z (Submodule.mem_sup_left hz)
        have : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
        have : 0 ≤ ‖f‖ * ‖z‖ := by positivity
        nlinarith
      · intro f x hx
        exact hΦ.2 f x (Submodule.mem_sup_left hx)
    · intro Φ hΦ
      simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hΦ ⊢
      refine ⟨⟨⟨⟨⟨⟨hΦ.1.1.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro f z₁ hz₁ z₂ hz₂
        exact hΦ.1.1.1.1.1.2 f z₁ (Submodule.mem_sup_right hz₁) z₂ (Submodule.mem_sup_right hz₂)
      · intro f c z hz
        exact hΦ.1.1.1.1.2 f c z (Submodule.mem_sup_right hz)
      · intro f₁ f₂ z hz
        exact hΦ.1.1.1.2 f₁ f₂ z (Submodule.mem_sup_right hz)
      · intro c f z hz
        exact hΦ.1.1.2 c f z (Submodule.mem_sup_right hz)
      · intro f z hz
        have hle := hΦ.1.2 f z (Submodule.mem_sup_right hz)
        have : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
        have : 0 ≤ ‖f‖ * ‖z‖ := by positivity
        nlinarith
      · intro f x hx
        exact hΦ.2 f x (Submodule.mem_sup_right hx)
  have : Nonempty I := ⟨⟨(⊥, 1), inferInstance, zero_lt_one, le_rfl⟩⟩
  obtain ⟨Φ, hΦ⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      A hA_dir hA_nonempty hA_compact hA_closed
  rw [mem_iInter] at hΦ
  have h_add_z : ∀ (f : StrongDual ℝ X) (z₁ z₂ : Z), Φ f (z₁ + z₂) = Φ f z₁ + Φ f z₂ := by
    intro f z₁ z₂
    let M : Submodule ℝ Z := Submodule.span ℝ ({z₁, z₂} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).1.1.1.1.1.2
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    exact hmem f z₁ (Submodule.subset_span (by simp)) z₂ (Submodule.subset_span (by simp))
  have h_smul_z : ∀ (f : StrongDual ℝ X) (c : ℝ) (z : Z), Φ f (c • z) = c * Φ f z := by
    intro f c z
    let M : Submodule ℝ Z := Submodule.span ℝ ({z} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).1.1.1.1.2
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    exact hmem f c z (Submodule.subset_span (by simp))
  have h_add_f : ∀ (f₁ f₂ : StrongDual ℝ X) (z : Z), Φ (f₁ + f₂) z = Φ f₁ z + Φ f₂ z := by
    intro f₁ f₂ z
    let M : Submodule ℝ Z := Submodule.span ℝ ({z} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).1.1.1.2
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    exact hmem f₁ f₂ z (Submodule.subset_span (by simp))
  have h_smul_f : ∀ (c : ℝ) (f : StrongDual ℝ X) (z : Z), Φ (c • f) z = c * Φ f z := by
    intro c f z
    let M : Submodule ℝ Z := Submodule.span ℝ ({z} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).1.1.2
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    exact hmem c f z (Submodule.subset_span (by simp))
  have h_bound : ∀ (f : StrongDual ℝ X) (z : Z), |Φ f z| ≤ ‖f‖ * ‖z‖ := by
    intro f z
    let M : Submodule ℝ Z := Submodule.span ℝ ({z} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hzM : z ∈ M := Submodule.subset_span (by simp)
    by_contra hlt
    push Not at hlt
    by_cases hfz : ‖f‖ * ‖z‖ = 0
    · have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).1.2
      simp only [mem_iInter, mem_ofPred_eq] at hmem
      have h1 := hmem f z hzM
      rw [mul_assoc, hfz, mul_zero] at h1
      linarith
    · have hfz_pos : 0 < ‖f‖ * ‖z‖ := lt_of_le_of_ne (by positivity) (Ne.symm hfz)
      let ε : ℝ := min 1 ((|Φ f z| - ‖f‖ * ‖z‖) / (2 * (‖f‖ * ‖z‖)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have hε_le : ε ≤ 1 := min_le_left _ _
      have hmem := (hΦ ⟨(M, ε), hM, hε_pos, hε_le⟩).1.2
      simp only [mem_iInter, mem_ofPred_eq] at hmem
      have h1 := hmem f z hzM
      have h2 : ε ≤ (|Φ f z| - ‖f‖ * ‖z‖) / (2 * (‖f‖ * ‖z‖)) := min_le_right _ _
      have h3 : ε * (‖f‖ * ‖z‖) ≤ (|Φ f z| - ‖f‖ * ‖z‖) / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * (‖f‖ * ‖z‖))).1 h2
        linarith
      have h4 : (1 + ε) * ‖f‖ * ‖z‖ = ‖f‖ * ‖z‖ + ε * (‖f‖ * ‖z‖) := by ring
      linarith
  have h_ext : ∀ (f : StrongDual ℝ X) (x : X), Φ f (ι x) = f x := by
    intro f x
    let M : Submodule ℝ Z := Submodule.span ℝ ({ι x} : Set Z)
    have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (by simp)
    have hmem := (hΦ ⟨(M, 1), hM, zero_lt_one, le_rfl⟩).2
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    exact hmem f x (Submodule.subset_span (by simp))
  let S₀ : StrongDual ℝ X → StrongDual ℝ Z := fun f ↦
    LinearMap.mkContinuous
      { toFun := fun z ↦ Φ f z
        map_add' := fun z₁ z₂ ↦ h_add_z f z₁ z₂
        map_smul' := fun c z ↦ h_smul_z f c z }
      ‖f‖ (fun z ↦ by simpa [Real.norm_eq_abs] using h_bound f z)
  have hS₀_norm : ∀ f : StrongDual ℝ X, ‖S₀ f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f)
      (fun z ↦ by simpa [Real.norm_eq_abs] using h_bound f z)
  let S : StrongDual ℝ X →L[ℝ] StrongDual ℝ Z :=
    LinearMap.mkContinuous
      { toFun := S₀
        map_add' := fun f₁ f₂ ↦ by
          ext z; exact h_add_f f₁ f₂ z
        map_smul' := fun c f ↦ by
          ext z; exact h_smul_f c f z }
      1 hS₀_norm
  refine ⟨S, ?_, ?_⟩
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one hS₀_norm
  · intro f x
    exact h_ext f x

/-- Gantmacher compactness lemma: for a compact linear operator `T : X →L[ℝ] W` into a normed
space `W` and any `Φ` in the closed unit ball of `X**`, there is a unique `w` in the compact set
`closure (T '' closedBall 0 1)` representing `T**(Φ)` on `W*`. -/
lemma exists_unique_gantmacher_limit {X W : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W) (hT : IsCompactOperator T)
    (Φ : StrongDual ℝ (StrongDual ℝ X)) (hΦ : ‖Φ‖ ≤ 1) :
    ∃! w : W, w ∈ closure (T '' closedBall (0 : X) 1) ∧
      ∀ g : StrongDual ℝ W, g w = Φ (g.comp T) := by
  let K : Set W := closure (T '' closedBall (0 : X) 1)
  have hK_compact : IsCompact K := hT.isCompact_closure_image_closedBall 1
  have hK_convex : Convex ℝ K :=
    ((convex_closedBall (0 : X) 1).linear_image T.toLinearMap).closure
  have huniq : ∀ w₁ w₂ : W,
      (∀ g : StrongDual ℝ W, g w₁ = Φ (g.comp T)) →
      (∀ g : StrongDual ℝ W, g w₂ = Φ (g.comp T)) → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂
    by_contra hne
    obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (w₁ - w₂) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : g (w₁ - w₂) = 0 := by rw [map_sub, hw₁ g, hw₂ g, sub_self]
    rw [h0] at hg
    exact sub_ne_zero.mpr hne (norm_eq_zero.mp hg.symm)
  let F : StrongDual ℝ W → Set W := fun g ↦ {w : W | g w = Φ (g.comp T)}
  have hex : (K ∩ ⋂ g : StrongDual ℝ W, F g).Nonempty := by
    classical
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨s, hs⟩ := hK_compact.elim_finite_subfamily_closed F
      (fun g ↦ isClosed_eq g.continuous continuous_const)
      (Set.disjoint_iff_inter_eq_empty.mpr h_empty)
    let L : W →L[ℝ] (↥s → ℝ) := ContinuousLinearMap.pi (fun i : ↥s ↦ i.1)
    let p : ↥s → ℝ := fun i ↦ Φ (i.1.comp T)
    let C : Set (↥s → ℝ) := L '' K
    have hC_compact : IsCompact C := hK_compact.image L.continuous
    have hC_closed : IsClosed C := hC_compact.isClosed
    have hC_convex : Convex ℝ C := hK_convex.linear_image L.toLinearMap
    have hp_not_mem : p ∉ C := by
      rintro ⟨w, hwK, hLw⟩
      have hwF : w ∈ ⋂ g ∈ s, F g := by
        simp only [mem_iInter, F, mem_ofPred_eq]
        intro g hg
        exact congr_fun hLw ⟨g, hg⟩
      exact Set.disjoint_left.mp hs hwK hwF
    obtain ⟨ψ, u, hψC, hψp⟩ :=
      geometric_hahn_banach_closed_point hC_convex hC_closed hp_not_mem
    let c : ↥s → ℝ := fun i ↦ ψ (Pi.single i (1 : ℝ))
    have hψ_eq : ∀ v : ↥s → ℝ, ψ v = ∑ i : ↥s, c i * v i := by
      intro v
      have hv : v = ∑ i : ↥s, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let g₀ : StrongDual ℝ W := ∑ i : ↥s, c i • i.1
    have hg₀_comp : g₀.comp T = ∑ i : ↥s, c i • (i.1.comp T) := by
      ext x
      simp [g₀]
    have hψp_eq : ψ p = Φ (g₀.comp T) := by
      rw [hψ_eq p, hg₀_comp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hψLT : ∀ x : X, ψ (L (T x)) = (g₀.comp T) x := by
      intro x
      rw [hψ_eq (L (T x))]
      simp [g₀, L]
    have hbound : ∀ x ∈ closedBall (0 : X) 1, (g₀.comp T) x < u := by
      intro x hx
      rw [← hψLT x]
      exact hψC _ ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩
    have hu_pos : 0 < u := by
      have h0 := hbound 0 (mem_closedBall_self zero_le_one)
      simpa using h0
    have hnorm : ‖g₀.comp T‖ ≤ u := by
      refine ContinuousLinearMap.opNorm_le_bound _ hu_pos.le fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have h1 : ‖x‖⁻¹ • x ∈ closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn),
            inv_mul_cancel₀ hxn.ne']
        have h2 : -(‖x‖⁻¹ • x) ∈ closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
        have hb1 := hbound _ h1
        have hb2 := hbound _ h2
        rw [map_smul, smul_eq_mul] at hb1
        rw [map_neg, map_smul, smul_eq_mul] at hb2
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := (mul_lt_mul_iff_right₀ hxn).mpr hb2
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at this
          linarith
        · have := (mul_lt_mul_iff_right₀ hxn).mpr hb1
          rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at this
          linarith
    have hΦ_le : Φ (g₀.comp T) ≤ u := by
      calc Φ (g₀.comp T) ≤ ‖Φ (g₀.comp T)‖ := le_abs_self _
        _ ≤ ‖Φ‖ * ‖g₀.comp T‖ := Φ.le_opNorm _
        _ ≤ 1 * u := mul_le_mul hΦ hnorm (norm_nonneg _) zero_le_one
        _ = u := one_mul u
    linarith [hψp, hψp_eq, hΦ_le]
  obtain ⟨w, hwK, hwF⟩ := hex
  have hw_eq : ∀ g : StrongDual ℝ W, g w = Φ (g.comp T) := by
    intro g
    exact mem_iInter.mp hwF g
  exact ⟨w, ⟨hwK, hw_eq⟩, fun w' ⟨_, hw'⟩ ↦ huniq w' w hw' hw_eq⟩

/-- Every real normed space with the finite-dimensional extension property into `X` has the
metric (norm-preserving) compact operator extension property from `X`. -/
theorem hasMetricCompactExtensionFrom_of_hasFiniteDimExtensionInto {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimExtensionInto X) :
    HasMetricCompactExtensionFrom X := by
  intro Z _ _ _ ι W _ _ _ T hT
  obtain ⟨S, hS_norm, hS_ext⟩ :=
    exists_dual_extension_operator_of_hasFiniteDimExtensionInto hX ι
  let Φ : Z → StrongDual ℝ (StrongDual ℝ X) := fun z ↦
    (ContinuousLinearMap.apply ℝ ℝ z).comp S
  have hΦ_norm : ∀ z : Z, ‖Φ z‖ ≤ ‖z‖ := fun z ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun f ↦ by
      change ‖S f z‖ ≤ ‖z‖ * ‖f‖
      calc ‖S f z‖ ≤ ‖S f‖ * ‖z‖ := (S f).le_opNorm z
        _ ≤ (‖S‖ * ‖f‖) * ‖z‖ := by gcongr; exact S.le_opNorm f
        _ ≤ (1 * ‖f‖) * ‖z‖ := by gcongr
        _ = ‖z‖ * ‖f‖ := by ring
  have hex : ∀ z : Z, ∃ w : W,
      (‖z‖ ≤ 1 → w ∈ closure (T '' closedBall (0 : X) 1)) ∧
      ∀ g : StrongDual ℝ W, g w = S (g.comp T) z := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · obtain ⟨w, ⟨hw_mem, hw_eq⟩, _⟩ :=
        exists_unique_gantmacher_limit T hT (Φ z) ((hΦ_norm z).trans hz)
      exact ⟨w, fun _ ↦ hw_mem, hw_eq⟩
    · have hz_pos : 0 < ‖z‖ := by linarith
      have hΦu : ‖Φ (‖z‖⁻¹ • z)‖ ≤ 1 := by
        calc ‖Φ (‖z‖⁻¹ • z)‖ ≤ ‖‖z‖⁻¹ • z‖ := hΦ_norm _
          _ = ‖z‖⁻¹ * ‖z‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz_pos)]
          _ = 1 := inv_mul_cancel₀ hz_pos.ne'
      obtain ⟨w, ⟨_, hw_eq⟩, _⟩ := exists_unique_gantmacher_limit T hT (Φ (‖z‖⁻¹ • z)) hΦu
      refine ⟨‖z‖ • w, fun h ↦ absurd h hz, fun g ↦ ?_⟩
      rw [map_smul, smul_eq_mul, hw_eq g]
      change ‖z‖ * S (g.comp T) (‖z‖⁻¹ • z) = S (g.comp T) z
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
  let T'fun : Z → W := fun z ↦ (hex z).choose
  have hT'mem : ∀ z : Z, ‖z‖ ≤ 1 → T'fun z ∈ closure (T '' closedBall (0 : X) 1) :=
    fun z ↦ (hex z).choose_spec.1
  have hT'dual : ∀ (z : Z) (g : StrongDual ℝ W), g (T'fun z) = S (g.comp T) z :=
    fun z ↦ (hex z).choose_spec.2
  have eq_of_forall_dual : ∀ u v : W, (∀ g : StrongDual ℝ W, g u = g v) → u = v := by
    intro u v h
    by_contra huv
    obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (u - v) (norm_ne_zero_iff.2 (sub_ne_zero.2 huv))
    have h0 : g (u - v) = 0 := by rw [map_sub, h g, sub_self]
    rw [h0] at hg
    exact sub_ne_zero.2 huv (norm_eq_zero.1 hg.symm)
  let T'lin : Z →ₗ[ℝ] W :=
    { toFun := T'fun
      map_add' := fun z₁ z₂ ↦ eq_of_forall_dual _ _ fun g ↦ by
        rw [hT'dual, map_add, map_add, hT'dual, hT'dual]
      map_smul' := fun c z ↦ eq_of_forall_dual _ _ fun g ↦ by
        simp only [RingHom.id_apply, hT'dual, map_smul] }
  have hT'bound : ∀ z : Z, ‖T'lin z‖ ≤ ‖T‖ * ‖z‖ := by
    intro z
    by_cases hz : T'lin z = 0
    · rw [hz, norm_zero]; positivity
    · obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector ℝ (T'lin z) (norm_ne_zero_iff.2 hz)
      have h1 : ‖T'lin z‖ = ‖S (g.comp T) z‖ := by
        rw [← hT'dual z g, show T'fun z = T'lin z from rfl, hg_eq]
        simp
      calc ‖T'lin z‖ = ‖S (g.comp T) z‖ := h1
        _ ≤ ‖S (g.comp T)‖ * ‖z‖ := (S (g.comp T)).le_opNorm z
        _ ≤ (‖S‖ * ‖g.comp T‖) * ‖z‖ := by gcongr; exact S.le_opNorm _
        _ ≤ (1 * (‖g‖ * ‖T‖)) * ‖z‖ := by gcongr; exact g.opNorm_comp_le T
        _ = ‖T‖ * ‖z‖ := by rw [hg_norm]; ring
  let T' : Z →L[ℝ] W := T'lin.mkContinuous ‖T‖ hT'bound
  refine ⟨T', ?_, ?_, ?_⟩
  · change IsCompactOperator T'.toLinearMap
    rw [isCompactOperator_iff_image_closedBall_subset_compact T'.toLinearMap zero_lt_one]
    refine ⟨closure (T '' closedBall (0 : X) 1), ?_, ?_⟩
    · exact (isCompactOperator_iff_isCompact_closure_image_closedBall
        T.toLinearMap zero_lt_one).1 hT
    · rintro _ ⟨z, hz, rfl⟩
      exact hT'mem z (by simpa [mem_closedBall_zero_iff] using hz)
  · intro x
    apply eq_of_forall_dual
    intro g
    change g (T'fun (ι x)) = g (T x)
    rw [hT'dual, hS_ext]
    rfl
  · exact ContinuousLinearMap.opNorm_le_bound T' (norm_nonneg T) hT'bound

/-- The metric compact operator extension property from `X` implies the `(1 + ε)` compact
operator extension property from `X`. -/
theorem hasCompactExtensionFrom_of_hasMetricCompactExtensionFrom {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasMetricCompactExtensionFrom X) :
    HasCompactExtensionFrom X := by
  intro Z _ _ _ ι W _ _ _ T hT ε hε
  obtain ⟨T', hT'c, hT'ext, hT'norm⟩ := hX Z ι W T hT
  refine ⟨T', hT'c, hT'ext, hT'norm.trans ?_⟩
  nlinarith [norm_nonneg T]

/-- The compact operator extension property into `X` implies the metric compact operator extension
property from `X`. -/
theorem hasMetricCompactExtensionFrom_of_hasCompactExtensionInto {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasCompactExtensionInto X) :
    HasMetricCompactExtensionFrom X :=
  hasMetricCompactExtensionFrom_of_hasFiniteDimExtensionInto
    (hasFiniteDimExtensionInto_of_hasCompactExtensionInto hX)

/-- The almost `(n, 2)`-ball intersection property for all `n` implies the metric compact operator
extension property from `X`. -/
theorem hasMetricCompactExtensionFrom_of_forall_hasAlmostBallIntersectionProperty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n) :
    HasMetricCompactExtensionFrom X :=
  hasMetricCompactExtensionFrom_of_hasFiniteDimExtensionInto
    (hasFiniteDimExtensionInto_of_hasAlmostBallIntersectionProperty hX)

/-- The finite-dimensional `ℓ_∞^n`-subspace approximation property implies the metric compact
operator extension property from `X`. -/
theorem hasMetricCompactExtensionFrom_of_hasFiniteDimLInftyApprox {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimLInftyApprox X) :
    HasMetricCompactExtensionFrom X :=
  hasMetricCompactExtensionFrom_of_forall_hasAlmostBallIntersectionProperty
    (hasAlmostBallIntersectionProperty_of_hasFiniteDimLInftyApprox hX)

/-! ### Section 6: Canonical Examples -/

/-- `ℓ_∞^m` satisfies the finite-dimensional `ℓ_∞^n`-subspace approximation property. -/
theorem hasFiniteDimLInftyApprox_piLp_top (m : ℕ) :
    HasFiniteDimLInftyApprox (PiLp ⊤ (fun _ : Fin m ↦ ℝ)) := by
  intro E _ ε hε
  let Φ : ↥(⊤ : Submodule ℝ (PiLp ⊤ (fun _ : Fin m ↦ ℝ))) ≃L[ℝ]
      PiLp ⊤ (fun _ : Fin m ↦ ℝ) :=
    { Submodule.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  refine ⟨⊤, m, Φ, le_top, fun x ↦ le_rfl, fun x ↦ ?_⟩
  change ‖(x : PiLp ⊤ (fun _ : Fin m ↦ ℝ))‖ ≤ (1 + ε) * ‖(x : PiLp ⊤ (fun _ : Fin m ↦ ℝ))‖
  nlinarith [norm_nonneg (x : PiLp ⊤ (fun _ : Fin m ↦ ℝ))]

/-- `ℓ_∞^m` has the compact operator extension property into `ℓ_∞^m`. -/
theorem hasCompactExtensionInto_piLp_top (m : ℕ) :
    HasCompactExtensionInto (PiLp ⊤ (fun _ : Fin m ↦ ℝ)) :=
  hasCompactExtensionInto_of_hasFiniteDimLInftyApprox (hasFiniteDimLInftyApprox_piLp_top m)

/-- `ℓ_∞^m` has the metric compact operator extension property from `ℓ_∞^m`. -/
theorem hasMetricCompactExtensionFrom_piLp_top (m : ℕ) :
    HasMetricCompactExtensionFrom (PiLp ⊤ (fun _ : Fin m ↦ ℝ)) :=
  hasMetricCompactExtensionFrom_of_hasCompactExtensionInto (hasCompactExtensionInto_piLp_top m)

/-- `ℓ_∞(α)` has the finite-dimensional extension property into `ℓ_∞(α)`. -/
theorem hasFiniteDimExtensionInto_lp_top (α : Type u) :
    HasFiniteDimExtensionInto (lp (fun _ : α ↦ ℝ) ⊤) :=
  hasFiniteDimExtensionInto_of_hasAlmostBallIntersectionProperty fun n ↦
    hasAlmostBallIntersectionProperty_of_exact (lp_hasBallIntersectionProperty_top α n)

/-- `ℓ_∞(α)` has the metric compact operator extension property from `ℓ_∞(α)`. -/
theorem hasMetricCompactExtensionFrom_lp_top (α : Type u) :
    HasMetricCompactExtensionFrom (lp (fun _ : α ↦ ℝ) ⊤) :=
  hasMetricCompactExtensionFrom_of_hasFiniteDimExtensionInto (hasFiniteDimExtensionInto_lp_top α)

end PaperLib.Analysis.Normed.L1Predual.CompactExtension
