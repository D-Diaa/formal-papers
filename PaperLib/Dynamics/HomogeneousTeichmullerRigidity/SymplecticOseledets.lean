module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RokhlinCone

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Symplectic Oseledets Reduction for the Rauzy–Veech Cocycle

Under standard Lean axioms, symplectic linear algebra and orbit-suspension reduction supporting
the proof of
`Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum`.

## Main declarations

- `Dynamics.exists_symplecticBasis`: every nondegenerate skew-symmetric bilinear form on a
  `2 * g`-dimensional real vector space admits a symplectic basis.
- `Dynamics.exists_isCompatibleHodge`: every nondegenerate skew-symmetric bilinear form on a
  `2 * g`-dimensional real vector space admits a compatible Hodge structure `J₀`.
- `Dynamics.exists_flag_symplecticBasis`: every complete isotropic-duality flag
  (`F_k ⊥ F_{2g - k}`) admits an adapted symplectic basis.
- `Dynamics.symplectic_flag_orthogonal_of_lyap`: any forward Oseledets filtration with strictly
  decreasing symmetric Lyapunov spectrum for a symplectic cocycle automatically satisfies
  `F_k ⊥ F_{2g - k}`.
- `Dynamics.forniAvilaViana_of_discrete_simple_flag`: reduces the continuous-time two-sided
  Oseledets conclusion of `Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum` to the
  existence of a discrete forward Oseledets filtration along return times to `π`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Cardinal Topology

namespace Dynamics

section SymplecticLinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every symplectic endomorphism on a finite-dimensional space with a nondegenerate bilinear form
is bijective (hence a linear equivalence). -/
theorem bijective_of_preserves_nondegenerate [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hnd : Ω.Nondegenerate) {T : Module.End ℝ V}
    (hT : ∀ u v : V, Ω (T u) (T v) = Ω u v) : Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply hnd.1 u
    intro v
    rw [← hT u v, hu, map_zero, LinearMap.zero_apply]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The linear equivalence associated to a symplectic endomorphism on a finite-dimensional
nondegenerate symplectic space. -/
noncomputable def symplecticEquiv [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hnd : Ω.Nondegenerate) {T : Module.End ℝ V}
    (hT : ∀ u v : V, Ω (T u) (T v) = Ω u v) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective T (bijective_of_preserves_nondegenerate hnd hT)

lemma symplecticEquiv_apply [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hnd : Ω.Nondegenerate) {T : Module.End ℝ V}
    (hT : ∀ u v : V, Ω (T u) (T v) = Ω u v) (u : V) :
    symplecticEquiv hnd hT u = T u := rfl

lemma symplecticEquiv_symm_preserves [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hnd : Ω.Nondegenerate) {T : Module.End ℝ V}
    (hT : ∀ u v : V, Ω (T u) (T v) = Ω u v) (u v : V) :
    Ω ((symplecticEquiv hnd hT).symm u) ((symplecticEquiv hnd hT).symm v) = Ω u v := by
  let e := symplecticEquiv hnd hT
  have h1 := hT (e.symm u) (e.symm v)
  have hu : T (e.symm u) = u := e.apply_symm_apply u
  have hv : T (e.symm v) = v := e.apply_symm_apply v
  rw [hu, hv] at h1
  exact h1.symm

/-- The Hodge norm of a nonzero vector is strictly positive. -/
lemma hodgeNorm_pos_of_ne_zero {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (hJ : IsCompatibleHodge Ω J) {u : V} (hu : u ≠ 0) :
    0 < hodgeNorm Ω J u := by
  rw [hodgeNorm_def, hodgeInner_def]
  exact Real.sqrt_pos.mpr ((isCompatibleHodge_iff.mp hJ).2.2.2 u hu)

/-- Nonnegativity of `hodgeInner Ω J u u` under a compatible Hodge structure. -/
private lemma hodgeInner_self_nonneg {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (hJ : IsCompatibleHodge Ω J) (u : V) : 0 ≤ hodgeInner Ω J u u := by
  by_cases hu : u = 0
  · subst hu; rw [hodgeInner_def, map_zero, LinearMap.zero_apply]
  · rw [hodgeInner_def]; exact ((isCompatibleHodge_iff.mp hJ).2.2.2 u hu).le

/-- Cauchy–Schwarz bound `|Ω u v| ≤ hodgeNorm Ω J u * hodgeNorm Ω J v` under a compatible
Hodge structure `J`. -/
theorem abs_bilin_le_hodgeNorm_mul {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
    (hJ : IsCompatibleHodge Ω J) (u v : V) :
    |Ω u v| ≤ hodgeNorm Ω J u * hodgeNorm Ω J v := by
  rcases isCompatibleHodge_iff.mp hJ with ⟨hskew, hJJ, hJpres, hJpos⟩
  let w : V := -J v
  have hJneg : Ω u v = hodgeInner Ω J u w := by
    rw [hodgeInner_def, show J w = v by simp [w, hJJ]]
  have hnorm_w : hodgeInner Ω J w w = hodgeInner Ω J v v := by
    rw [hodgeInner_def, hodgeInner_def]
    simp only [w, map_neg, LinearMap.neg_apply, neg_neg, hJpres]
  have hcs_sq : (hodgeInner Ω J u w) ^ 2 ≤ hodgeInner Ω J u u * hodgeInner Ω J w w := by
    by_cases hu : u = 0
    · subst hu; simp [hodgeInner_def]
    · have ha : 0 < hodgeInner Ω J u u := by rw [hodgeInner_def]; exact hJpos u hu
      set t : ℝ := -(hodgeInner Ω J u w) / hodgeInner Ω J u u
      have h0 : 0 ≤ hodgeInner Ω J (t • u + w) (t • u + w) := hodgeInner_self_nonneg hJ _
      have hexp : hodgeInner Ω J (t • u + w) (t • u + w) =
          t ^ 2 * hodgeInner Ω J u u + 2 * t * hodgeInner Ω J u w + hodgeInner Ω J w w := by
        rw [hodgeInner_add_left, hodgeInner_add_right, hodgeInner_add_right,
          hodgeInner_smul_left, hodgeInner_smul_right, hodgeInner_smul_left,
          hodgeInner_smul_right, hJ.hodgeInner_symm w u]
        ring
      rw [hexp] at h0
      have hcalc : (t ^ 2 * hodgeInner Ω J u u + 2 * t * hodgeInner Ω J u w +
          hodgeInner Ω J w w) * hodgeInner Ω J u u =
          hodgeInner Ω J u u * hodgeInner Ω J w w - (hodgeInner Ω J u w) ^ 2 := by
        dsimp only [t]; field_simp [ha.ne']; ring
      nlinarith [mul_nonneg h0 ha.le]
  rw [hJneg, hodgeNorm_def, hodgeNorm_def, ← Real.sqrt_mul (hodgeInner_self_nonneg hJ u),
    ← hnorm_w]
  exact Real.abs_le_sqrt hcs_sq

/-- Orthogonal complement of a two-dimensional hyperbolic plane `span{e, f}` with `Ω e f = 1`. -/
private def sympPlaneOrth (Ω : LinearMap.BilinForm ℝ V) (e f : V) : Submodule ℝ V :=
  LinearMap.ker (Ω e) ⊓ LinearMap.ker (Ω f)

private lemma mem_sympPlaneOrth_iff {Ω : LinearMap.BilinForm ℝ V} {e f w : V} :
    w ∈ sympPlaneOrth Ω e f ↔ Ω e w = 0 ∧ Ω f w = 0 := Iff.rfl

private lemma sympPlaneOrth_restrict_nondegenerate {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {e f : V} (hef : Ω e f = 1) :
    (Ω.restrict (sympPlaneOrth Ω e f)).Nondegenerate := by
  have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
  have hfe : Ω f e = -1 := by rw [hskew f e, hef]
  refine ⟨fun ⟨w, hwe, hwf⟩ hw ↦ Subtype.ext ?_,
    fun ⟨w, hwe, hwf⟩ hw ↦ Subtype.ext ?_⟩
  · apply hnd.1 w
    intro v
    let w' : V := v + Ω f v • e - Ω e v • f
    have hw'_mem : w' ∈ sympPlaneOrth Ω e f := by
      rw [mem_sympPlaneOrth_iff]
      refine ⟨?_, ?_⟩
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself e, hef]; ring
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself f, hfe]; ring
    have h0 : Ω w w' = 0 := hw ⟨w', hw'_mem⟩
    have hwe' : Ω w e = 0 := by rw [hskew w e, hwe, neg_zero]
    have hwf' : Ω w f = 0 := by rw [hskew w f, hwf, neg_zero]
    have hexp : Ω w w' = Ω w v := by
      simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hwe', hwf']; ring
    rwa [hexp] at h0
  · apply hnd.2 w
    intro v
    let w' : V := v + Ω f v • e - Ω e v • f
    have hw'_mem : w' ∈ sympPlaneOrth Ω e f := by
      rw [mem_sympPlaneOrth_iff]
      refine ⟨?_, ?_⟩
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself e, hef]; ring
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself f, hfe]; ring
    have h0 : Ω w' w = 0 := hw ⟨w', hw'_mem⟩
    have hwe' : Ω e w = 0 := hwe
    have hwf' : Ω f w = 0 := hwf
    have hexp : Ω w' w = Ω v w := by
      simp only [w', map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hwe', hwf']; ring
    rwa [hexp] at h0

private lemma finrank_sympPlaneOrth [FiniteDimensional ℝ V] {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) {e f : V} (hef : Ω e f = 1) :
    Module.finrank ℝ (sympPlaneOrth Ω e f) + 2 = Module.finrank ℝ V := by
  have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
  have hfe : Ω f e = -1 := by rw [hskew f e, hef]
  let P : Submodule ℝ V := Submodule.span ℝ ({e, f} : Set V)
  have hdisj : Disjoint (sympPlaneOrth Ω e f) P := by
    rw [Submodule.disjoint_def]
    intro x hxW hxP
    rw [Submodule.mem_span_pair] at hxP
    rcases hxP with ⟨a, b, rfl⟩
    rw [mem_sympPlaneOrth_iff] at hxW
    have hb : b = 0 := by
      have h1 := hxW.1
      simp only [map_add, map_smul, smul_eq_mul, hself e, hef] at h1
      linarith
    have ha : a = 0 := by
      have h2 := hxW.2
      simp only [map_add, map_smul, smul_eq_mul, hself f, hfe] at h2
      linarith
    simp [ha, hb]
  have hsup : sympPlaneOrth Ω e f ⊔ P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let w' : V := v + Ω f v • e - Ω e v • f
    have hw' : w' ∈ sympPlaneOrth Ω e f := by
      rw [mem_sympPlaneOrth_iff]
      refine ⟨?_, ?_⟩
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself e, hef]; ring
      · simp only [w', map_sub, map_add, map_smul, smul_eq_mul, hself f, hfe]; ring
    have hp : (-Ω f v) • e + Ω e v • f ∈ P := by
      rw [Submodule.mem_span_pair]
      exact ⟨-Ω f v, Ω e v, rfl⟩
    have hv : v = w' + ((-Ω f v) • e + Ω e v • f) := by
      simp only [w', neg_smul]; abel
    rw [hv]
    exact Submodule.add_mem_sup hw' hp
  have hli : LinearIndependent ℝ ![e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : Ω e (∑ j : Fin 2, c j • ![e, f] j) = 0 := by rw [hc, map_zero]
    have h2 : Ω f (∑ j : Fin 2, c j • ![e, f] j) = 0 := by rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, smul_eq_mul, hself e, hself f, hef, hfe] at h1 h2
    fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  have hPdim : Module.finrank ℝ P = 2 := by
    have hrange : Submodule.span ℝ (Set.range ![e, f]) = P := by
      congr 1; ext x; simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (sympPlaneOrth Ω e f) P
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_top, hPdim] at hadd
  exact hadd.symm

/-- Every nondegenerate skew-symmetric bilinear form on a `2 * g`-dimensional real vector space
admits a symplectic basis `(b 0, ..., b (2g - 1))` paired by `Fin.rev`. -/
theorem exists_symplecticBasis [FiniteDimensional ℝ V] {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {g : ℕ}
    (hdim : Module.finrank ℝ V = 2 * g) :
    ∃ b : Module.Basis (Fin (2 * g)) ℝ V,
      (∀ i j : Fin (2 * g), j ≠ i.rev → Ω (b i) (b j) = 0) ∧
      (∀ i : Fin g,
        Ω (b ⟨i.1, by omega⟩) (b (⟨i.1, by omega⟩ : Fin (2 * g)).rev) = 1) := by
  induction g generalizing V with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    have hemp : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Fin.elim0 i⟩
    let b0 : Module.Basis (Fin (2 * 0)) ℝ V :=
      Module.Basis.ofEquivFun
        { toFun := fun _ i ↦ Fin.elim0 i
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
          map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
          map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
    exact ⟨b0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ g ih =>
    have hpos : 0 < Module.finrank ℝ V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨e, he⟩ := exists_ne (0 : V)
    have hne : ∃ f₀ : V, Ω e f₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact he (hnd.1 e h)
    obtain ⟨f₀, hf₀⟩ := hne
    let f : V := (Ω e f₀)⁻¹ • f₀
    have hef : Ω e f = 1 := by simp [f, inv_mul_cancel₀ hf₀]
    let W := sympPlaneOrth Ω e f
    have hWdim : Module.finrank ℝ W = 2 * g := by
      have h1 := finrank_sympPlaneOrth hskew hef
      dsimp only [W]; omega
    have hWskew : ∀ u v : W, Ω.restrict W u v = -(Ω.restrict W v u) := fun u v ↦ hskew u.1 v.1
    have hWnd : (Ω.restrict W).Nondegenerate := sympPlaneOrth_restrict_nondegenerate hskew hnd hef
    obtain ⟨bW, hbW_orth, hbW_one⟩ := ih hWskew hWnd hWdim
    let vec : Fin (2 * (g + 1)) → V := fun i ↦
      if h0 : i.1 = 0 then e
      else if hlast : i.1 = 2 * g + 1 then f
      else (bW ⟨i.1 - 1, by omega⟩ : V)
    have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
    have hvec_orth : ∀ i j : Fin (2 * (g + 1)), j ≠ i.rev → Ω (vec i) (vec j) = 0 := by
      intro i j hne
      dsimp only [vec]
      split_ifs with hi0 hil hj0 hjl hj0 hjl hj0 hjl
      · exact hself e
      · exfalso; apply hne; ext; simp [Fin.val_rev]; omega
      · exact (bW ⟨j.1 - 1, by omega⟩).2.1
      · exfalso; apply hne; ext; simp [Fin.val_rev]; omega
      · exact hself f
      · exact (bW ⟨j.1 - 1, by omega⟩).2.2
      · rw [hskew, (bW ⟨i.1 - 1, by omega⟩).2.1, neg_zero]
      · rw [hskew, (bW ⟨i.1 - 1, by omega⟩).2.2, neg_zero]
      · have hne' : (⟨j.1 - 1, by omega⟩ : Fin (2 * g)) ≠
            (⟨i.1 - 1, by omega⟩ : Fin (2 * g)).rev := by
          intro heq
          apply hne
          have hval := congrArg Fin.val heq
          simp only [Fin.val_rev] at hval
          ext; simp [Fin.val_rev]; omega
        exact hbW_orth ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ hne'
    have hvec_one : ∀ i : Fin (g + 1),
        Ω (vec ⟨i.1, by omega⟩) (vec (⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev) = 1 := by
      intro i
      dsimp only [vec]
      by_cases hi0 : i.1 = 0
      · have hrev : ((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) = 2 * g + 1 := by
          simp [Fin.val_rev]; omega
        simp [hi0, hef]
      · have hrev_ne0 : ((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) ≠ 0 := by
          simp [Fin.val_rev]; omega
        have hrev_nelast : ((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) ≠ 2 * g + 1 := by
          simp [Fin.val_rev]; omega
        have hilast : i.1 ≠ 2 * g + 1 := by omega
        simp only [hi0, hilast, hrev_ne0, hrev_nelast, ↓reduceDIte]
        have hidx : (⟨((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) - 1, by omega⟩ :
            Fin (2 * g)) = (⟨i.1 - 1, by omega⟩ : Fin (2 * g)).rev := by
          ext; simp [Fin.val_rev]; omega
        rw [hidx]
        exact hbW_one ⟨i.1 - 1, by omega⟩
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hpair : Ω (∑ j, c j • vec j) (vec i.rev) = 0 := by
        rw [hc, map_zero, LinearMap.zero_apply]
      rw [map_sum] at hpair
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hpair
      have hsingle : ∑ j : Fin (2 * (g + 1)), c j * Ω (vec j) (vec i.rev) =
          c i * Ω (vec i) (vec i.rev) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hne : i.rev ≠ j.rev := fun h ↦ hji (Fin.rev_injective h.symm)
          rw [hvec_orth j i.rev hne, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsingle] at hpair
      have hnonzero : Ω (vec i) (vec i.rev) ≠ 0 := by
        by_cases hlt : i.1 < g + 1
        · have h1 := hvec_one ⟨i.1, hlt⟩
          have heq : (⟨i.1, by omega⟩ : Fin (2 * (g + 1))) = i := Fin.ext rfl
          rw [heq] at h1; linarith
        · have hrev_lt : i.rev.1 < g + 1 := by simp [Fin.val_rev]; omega
          have h1 := hvec_one ⟨i.rev.1, hrev_lt⟩
          have heq : (⟨i.rev.1, by omega⟩ : Fin (2 * (g + 1))) = i.rev := Fin.ext rfl
          rw [heq, Fin.rev_rev] at h1
          rw [hskew, h1]; norm_num
      exact (mul_eq_zero.mp hpair).resolve_right hnonzero
    let b : Module.Basis (Fin (2 * (g + 1))) ℝ V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    refine ⟨b, fun i j hne ↦ ?_, fun i ↦ ?_⟩
    · simpa [b] using hvec_orth i j hne
    · simpa [b] using hvec_one i

/-- Every nondegenerate skew-symmetric bilinear form on a `2 * g`-dimensional real vector space
admits a compatible Hodge structure `J₀`. -/
theorem exists_isCompatibleHodge [FiniteDimensional ℝ V] {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {g : ℕ}
    (hdim : Module.finrank ℝ V = 2 * g) :
    ∃ J₀ : Module.End ℝ V, IsCompatibleHodge Ω J₀ := by
  obtain ⟨b, hb_orth, hb_one⟩ := exists_symplecticBasis hskew hnd hdim
  let sgn : Fin (2 * g) → ℝ := fun i ↦ if i.1 < g then 1 else -1
  let J₀ : Module.End ℝ V := b.constr ℝ fun i ↦ sgn i • b i.rev
  have hJb : ∀ i : Fin (2 * g), J₀ (b i) = sgn i • b i.rev := fun i ↦ by simp [J₀]
  have hsgn_rev : ∀ i : Fin (2 * g), sgn i.rev = -sgn i := fun i ↦ by
    dsimp only [sgn]
    simp only [Fin.val_rev]
    split_ifs <;> first | omega | ring
  have hsgn_sq : ∀ i : Fin (2 * g), sgn i * sgn i = 1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hpair : ∀ i : Fin (2 * g), Ω (b i) (J₀ (b i)) = 1 := fun i ↦ by
    rw [hJb]
    simp only [map_smul, smul_eq_mul, sgn]
    split_ifs with h
    · have h1 := hb_one ⟨i.1, h⟩
      have heq : (⟨i.1, by omega⟩ : Fin (2 * g)) = i := Fin.ext rfl
      rw [heq] at h1; linarith
    · have hrev : i.rev.1 < g := by simp [Fin.val_rev]; omega
      have h1 := hb_one ⟨i.rev.1, hrev⟩
      have heq : (⟨i.rev.1, by omega⟩ : Fin (2 * g)) = i.rev := Fin.ext rfl
      rw [heq, Fin.rev_rev] at h1
      rw [hskew (b i) (b i.rev), h1]; ring
  have hJJ : ∀ u : V, J₀ (J₀ u) = -u := by
    intro u
    conv_lhs => rw [← b.sum_repr u]
    conv_rhs => rw [← b.sum_repr u]
    rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hJb, map_smul, map_smul, hJb, smul_smul, smul_smul, hsgn_rev, Fin.rev_rev]
    have : b.repr u i * sgn i * -sgn i = -(b.repr u i) := by
      rw [mul_assoc, mul_neg, hsgn_sq]; ring
    rw [this, neg_smul]
  have hJpres : ∀ u v : V, Ω (J₀ u) (J₀ v) = Ω u v := by
    intro u v
    rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hJb, hJb, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hij : j = i.rev
    · subst hij
      rw [Fin.rev_rev, hsgn_rev, hskew (b i.rev) (b i)]
      have h1 : (-sgn i) * (sgn i * -Ω (b i) (b i.rev)) =
          (sgn i * sgn i) * Ω (b i) (b i.rev) := by
        ring
      rw [h1, hsgn_sq, one_mul]
    · have hne : j.rev ≠ i.rev.rev := fun h ↦ hij (Fin.rev_injective h)
      rw [hb_orth i j hij, hb_orth i.rev j.rev hne, mul_zero, mul_zero]
  have hJpos : ∀ u : V, u ≠ 0 → 0 < Ω u (J₀ u) := by
    intro u hu
    have hcalc : Ω u (J₀ u) = ∑ i : Fin (2 * g), (b.repr u i) ^ 2 := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [hpair, mul_one, sq]
      · intro j _ hji
        rw [hJb, map_smul, smul_eq_mul]
        have hne : i.rev ≠ j.rev := fun h ↦ hji (Fin.rev_injective h.symm)
        rw [hb_orth j i.rev hne]; ring
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hcalc]
    have hex : ∃ i : Fin (2 * g), b.repr u i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      rw [← b.sum_repr u]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact ⟨J₀, isCompatibleHodge_iff.mpr ⟨hskew, hJJ, hJpres, hJpos⟩⟩

/-- Every complete flag `F 0 = ⊤ > F 1 > ... > F (2g) = ⊥` satisfying symplectic orthogonality
`F k ⊥ F (2g - k)` admits an adapted symplectic basis `(b 0, ..., b (2g - 1))` with
`b i ∈ F i \ F (i + 1)`. -/
theorem exists_flag_symplecticBasis [FiniteDimensional ℝ V] {Ω : LinearMap.BilinForm ℝ V}
    (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate) {g : ℕ}
    (hdim : Module.finrank ℝ V = 2 * g) (F : Fin (2 * g + 1) → Submodule ℝ V)
    (hF0 : F 0 = ⊤) (hFlast : F (Fin.last (2 * g)) = ⊥) (hFanti : Antitone F)
    (hFdim : ∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1)
    (hForth : ∀ (k : Fin (2 * g + 1)) (u v : V),
      u ∈ F k → v ∈ F ⟨2 * g - k.1, by omega⟩ → Ω u v = 0) :
    ∃ b : Module.Basis (Fin (2 * g)) ℝ V,
      (∀ i : Fin (2 * g), b i ∈ F i.castSucc ∧ b i ∉ F i.succ) ∧
      (∀ i j : Fin (2 * g), j ≠ i.rev → Ω (b i) (b j) = 0) ∧
      (∀ i : Fin g,
        Ω (b ⟨i.1, by omega⟩) (b (⟨i.1, by omega⟩ : Fin (2 * g)).rev) = 1) := by
  induction g generalizing V with
  | zero =>
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    let b0 : Module.Basis (Fin (2 * 0)) ℝ V :=
      Module.Basis.ofEquivFun
        { toFun := fun _ i ↦ Fin.elim0 i
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
          map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
          map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
    exact ⟨b0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ g ih =>
    have hself : ∀ u : V, Ω u u = 0 := fun u ↦ by linarith [hskew u u]
    let klast : Fin (2 * (g + 1) + 1) := ⟨2 * g + 1, by omega⟩
    have hklast_dim : Module.finrank ℝ (F klast) = 1 := by
      have h := hFdim klast; dsimp only [klast] at h ⊢; omega
    have hnt_last : Nontrivial (F klast) :=
      Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ (F klast) by omega)
    obtain ⟨⟨f, hf_mem⟩, hf_ne_sub⟩ := exists_ne (0 : F klast)
    have hf_ne : f ≠ 0 := fun h ↦ hf_ne_sub (Subtype.ext h)
    have hFlast_eq : F klast = Submodule.span ℝ {f} := by
      have hle : Submodule.span ℝ {f} ≤ F klast := Submodule.span_le.mpr (by simpa using hf_mem)
      have hdim_span : Module.finrank ℝ (Submodule.span ℝ {f}) = 1 :=
        finrank_span_singleton hf_ne
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    have hex_e : ∃ e₀ : V, Ω e₀ f ≠ 0 := by
      by_contra h
      push Not at h
      exact hf_ne (hnd.2 f h)
    obtain ⟨e₀, he₀⟩ := hex_e
    let e : V := (Ω e₀ f)⁻¹ • e₀
    have hef : Ω e f = 1 := by
      simp only [e, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ he₀]
    have hfe : Ω f e = -1 := by rw [hskew f e, hef]
    have he_not_F1 : e ∉ F ⟨1, by omega⟩ := by
      intro he1
      have h0 : Ω e f = 0 := hForth ⟨1, by omega⟩ e f he1 hf_mem
      linarith
    have hf_orth_F1 : ∀ u ∈ F ⟨1, by omega⟩, Ω f u = 0 := by
      intro u hu
      rw [hskew f u, hForth ⟨1, by omega⟩ u f hu hf_mem, neg_zero]
    let W := sympPlaneOrth Ω e f
    have hW_le_F1 : W ≤ F ⟨1, by omega⟩ := by
      have hF1_le_ker : F ⟨1, by omega⟩ ≤ LinearMap.ker (Ω f) := fun u hu ↦ hf_orth_F1 u hu
      have hker_dim : Module.finrank ℝ (LinearMap.ker (Ω f)) + 1 = 2 * (g + 1) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (Ω f)
        have hrg : Module.finrank ℝ (LinearMap.range (Ω f)) = 1 := by
          have hrg_le : Module.finrank ℝ (LinearMap.range (Ω f)) ≤ 1 := by
            have := Submodule.finrank_le (LinearMap.range (Ω f))
            simpa using this
          have hrg_pos : 0 < Module.finrank ℝ (LinearMap.range (Ω f)) := by
            apply Module.finrank_pos_iff.mpr
            exact ⟨⟨Ω f e, ⟨e, rfl⟩⟩, 0, fun h ↦ by
              have := congrArg Subtype.val h; simp [hfe] at this⟩
          omega
        omega
      have hF1_eq_ker : F ⟨1, by omega⟩ = LinearMap.ker (Ω f) := by
        apply Submodule.eq_of_le_of_finrank_eq hF1_le_ker
        have h1 := hFdim ⟨1, by omega⟩
        dsimp only at h1; omega
      rw [hF1_eq_ker]
      exact inf_le_right
    have hWdim : Module.finrank ℝ W = 2 * g := by
      have h1 := finrank_sympPlaneOrth hskew hef
      dsimp only [W]; omega
    let F' : Fin (2 * g + 1) → Submodule ℝ W := fun k ↦
      (F ⟨k.1 + 1, by omega⟩).comap W.subtype
    have hF'0 : F' 0 = ⊤ := by
      rw [eq_top_iff]; intro w _; exact hW_le_F1 w.2
    have hF'last : F' (Fin.last (2 * g)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨w, hwW⟩ hw
      have hw_mem : w ∈ F klast := hw
      rw [hFlast_eq, Submodule.mem_span_singleton] at hw_mem
      rcases hw_mem with ⟨c, rfl⟩
      have h0 : Ω e (c • f) = 0 := hwW.1
      simp only [map_smul, smul_eq_mul, hef, mul_one] at h0
      ext; simp [h0]
    have hF'anti : Antitone F' := fun i j hij ↦
      Submodule.comap_mono (hFanti
        (show (⟨i.1 + 1, by omega⟩ : Fin _) ≤ ⟨j.1 + 1, by omega⟩ from
          Nat.add_le_add_right hij 1))
    have hF'dim : ∀ k : Fin (2 * g + 1), Module.finrank ℝ (F' k) = 2 * g - k.1 := by
      intro k
      let Fk := F ⟨k.1 + 1, by omega⟩
      have hf_in_Fk : f ∈ Fk := hFanti (show (⟨k.1 + 1, by omega⟩ : Fin _) ≤ klast by
        change k.1 + 1 ≤ 2 * g + 1; omega) hf_mem
      have hFk_le_F1 : Fk ≤ F ⟨1, by omega⟩ :=
        hFanti (show (⟨1, by omega⟩ : Fin _) ≤ ⟨k.1 + 1, by omega⟩ by
          change 1 ≤ k.1 + 1; omega)
      have hmap : Fk = (F' k).map W.subtype ⊔ Submodule.span ℝ {f} := by
        apply le_antisymm
        · intro u hu
          let w' : V := u - Ω e u • f
          have hw'W : w' ∈ W := by
            rw [mem_sympPlaneOrth_iff]
            exact ⟨by simp [w', hef], by simp [w', hf_orth_F1 u (hFk_le_F1 hu), hself f]⟩
          have hw'Fk : w' ∈ Fk := Fk.sub_mem hu (Fk.smul_mem _ hf_in_Fk)
          have hu_eq : u = w' + Ω e u • f := by simp [w']
          rw [hu_eq]
          exact Submodule.add_mem_sup ⟨⟨w', hw'W⟩, hw'Fk, rfl⟩
            (Submodule.mem_span_singleton.mpr ⟨Ω e u, rfl⟩)
        · refine sup_le ?_ (Submodule.span_le.mpr (by simpa using hf_in_Fk))
          rintro _ ⟨w, hw, rfl⟩; exact hw
      have hdisj_k : Disjoint ((F' k).map W.subtype) (Submodule.span ℝ {f}) := by
        rw [Submodule.disjoint_def]
        rintro _ ⟨w, _, rfl⟩ hx
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, hc⟩
        have h0 : Ω e w.1 = 0 := w.2.1
        change c • f = w.1 at hc
        rw [← hc, map_smul, smul_eq_mul, hef, mul_one] at h0
        change w.1 = 0
        rw [← hc, h0, zero_smul]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq ((F' k).map W.subtype)
        (Submodule.span ℝ {f})
      rw [← hmap, hdisj_k.eq_bot, finrank_bot, add_zero, finrank_span_singleton hf_ne,
        Submodule.finrank_map_subtype_eq] at hadd
      have hdim_k := hFdim ⟨k.1 + 1, by omega⟩
      dsimp only [Fk] at hadd hdim_k
      omega
    have hF'orth : ∀ (k : Fin (2 * g + 1)) (u v : W),
        u ∈ F' k → v ∈ F' ⟨2 * g - k.1, by omega⟩ → Ω.restrict W u v = 0 := by
      intro k u v hu hv
      have hidx : (⟨2 * (g + 1) - (k.1 + 1), by omega⟩ : Fin (2 * (g + 1) + 1)) =
          ⟨(2 * g - k.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv' : v.1 ∈ F ⟨2 * (g + 1) - (k.1 + 1), by omega⟩ := hidx ▸ hv
      exact hForth ⟨k.1 + 1, by omega⟩ u.1 v.1 hu hv'
    obtain ⟨bW, hbW_flag, hbW_orth, hbW_one⟩ :=
      ih (fun u v ↦ hskew u.1 v.1) (sympPlaneOrth_restrict_nondegenerate hskew hnd hef)
        hWdim F' hF'0 hF'last hF'anti hF'dim hF'orth
    let vec : Fin (2 * (g + 1)) → V := fun i ↦
      if h0 : i.1 = 0 then e
      else if hlast : i.1 = 2 * g + 1 then f
      else (bW ⟨i.1 - 1, by omega⟩ : V)
    have hvec_orth : ∀ i j : Fin (2 * (g + 1)), j ≠ i.rev → Ω (vec i) (vec j) = 0 := by
      intro i j hne
      dsimp only [vec]
      split_ifs with hi0 hil hj0 hjl hj0 hjl hj0 hjl
      · exact hself e
      · exfalso; apply hne; ext; simp [Fin.val_rev]; omega
      · exact (bW ⟨j.1 - 1, by omega⟩).2.1
      · exfalso; apply hne; ext; simp [Fin.val_rev]; omega
      · exact hself f
      · exact (bW ⟨j.1 - 1, by omega⟩).2.2
      · rw [hskew, (bW ⟨i.1 - 1, by omega⟩).2.1, neg_zero]
      · rw [hskew, (bW ⟨i.1 - 1, by omega⟩).2.2, neg_zero]
      · have hne' : (⟨j.1 - 1, by omega⟩ : Fin (2 * g)) ≠
            (⟨i.1 - 1, by omega⟩ : Fin (2 * g)).rev := by
          intro heq
          apply hne
          have hval := congrArg Fin.val heq
          simp only [Fin.val_rev] at hval
          ext; simp [Fin.val_rev]; omega
        exact hbW_orth ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ hne'
    have hvec_one : ∀ i : Fin (g + 1),
        Ω (vec ⟨i.1, by omega⟩) (vec (⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev) = 1 := by
      intro i
      dsimp only [vec]
      by_cases hi0 : i.1 = 0
      · simp [hi0, hef]
      · have hrev_ne0 : ((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) ≠ 0 := by
          simp [Fin.val_rev]; omega
        have hrev_nelast : ((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) ≠ 2 * g + 1 := by
          simp [Fin.val_rev]; omega
        have hilast : i.1 ≠ 2 * g + 1 := by omega
        simp only [hi0, hilast, hrev_ne0, hrev_nelast, ↓reduceDIte]
        have hidx : (⟨((⟨i.1, by omega⟩ : Fin (2 * (g + 1))).rev : ℕ) - 1, by omega⟩ :
            Fin (2 * g)) = (⟨i.1 - 1, by omega⟩ : Fin (2 * g)).rev := by
          ext; simp [Fin.val_rev]; omega
        rw [hidx]
        exact hbW_one ⟨i.1 - 1, by omega⟩
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hpair : Ω (∑ j, c j • vec j) (vec i.rev) = 0 := by
        rw [hc, map_zero, LinearMap.zero_apply]
      rw [map_sum] at hpair
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hpair
      have hsingle : ∑ j : Fin (2 * (g + 1)), c j * Ω (vec j) (vec i.rev) =
          c i * Ω (vec i) (vec i.rev) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hne : i.rev ≠ j.rev := fun h ↦ hji (Fin.rev_injective h.symm)
          rw [hvec_orth j i.rev hne, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsingle] at hpair
      have hnonzero : Ω (vec i) (vec i.rev) ≠ 0 := by
        by_cases hlt : i.1 < g + 1
        · have h1 := hvec_one ⟨i.1, hlt⟩
          have heq : (⟨i.1, by omega⟩ : Fin (2 * (g + 1))) = i := Fin.ext rfl
          rw [heq] at h1; linarith
        · have hrev_lt : i.rev.1 < g + 1 := by simp [Fin.val_rev]; omega
          have h1 := hvec_one ⟨i.rev.1, hrev_lt⟩
          have heq : (⟨i.rev.1, by omega⟩ : Fin (2 * (g + 1))) = i.rev := Fin.ext rfl
          rw [heq, Fin.rev_rev] at h1
          rw [hskew, h1]; norm_num
      exact (mul_eq_zero.mp hpair).resolve_right hnonzero
    let b : Module.Basis (Fin (2 * (g + 1))) ℝ V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    have hvec_flag : ∀ i : Fin (2 * (g + 1)), vec i ∈ F i.castSucc ∧ vec i ∉ F i.succ := by
      intro i
      dsimp only [vec]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        have hc : i.castSucc = 0 := Fin.ext hi0
        have hs : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
        rw [hc, hF0, hs]
        exact ⟨trivial, he_not_F1⟩
      · by_cases hilast : i.1 = 2 * g + 1
        · simp only [hilast, ↓reduceDIte]
          have hc : i.castSucc = klast := Fin.ext hilast
          have hs : i.succ = Fin.last (2 * (g + 1)) :=
            Fin.ext (by simp [Fin.val_succ, hilast]; omega)
          rw [hc, hs, hFlast]
          exact ⟨hf_mem, fun hf0 ↦ hf_ne hf0⟩
        · simp only [hi0, hilast, ↓reduceDIte]
          have hfl := hbW_flag ⟨i.1 - 1, by omega⟩
          have hc : (⟨(⟨i.1 - 1, by omega⟩ : Fin (2 * g)).castSucc.1 + 1, by omega⟩ :
              Fin (2 * (g + 1) + 1)) = i.castSucc := Fin.ext (by dsimp; omega)
          have hs : (⟨(⟨i.1 - 1, by omega⟩ : Fin (2 * g)).succ.1 + 1, by omega⟩ :
              Fin (2 * (g + 1) + 1)) = i.succ := Fin.ext (by simp [Fin.val_succ]; omega)
          have h1 : (bW ⟨i.1 - 1, by omega⟩ : V) ∈ F ⟨(⟨i.1 - 1, by omega⟩ :
              Fin (2 * g)).castSucc.1 + 1, by omega⟩ := hfl.1
          have h2 : (bW ⟨i.1 - 1, by omega⟩ : V) ∉ F ⟨(⟨i.1 - 1, by omega⟩ :
              Fin (2 * g)).succ.1 + 1, by omega⟩ := hfl.2
          exact ⟨hc ▸ h1, hs ▸ h2⟩
    refine ⟨b, fun i ↦ ?_, fun i j hne ↦ ?_, fun i ↦ ?_⟩
    · simpa [b] using hvec_flag i
    · simpa [b] using hvec_orth i j hne
    · simpa [b] using hvec_one i

/-- Any complete forward Oseledets flag for a symplectic sequence with strictly decreasing
symmetric exponents automatically satisfies `F k ⊥ F (2g - k)`. -/
theorem symplectic_flag_orthogonal_of_lyap {Ω : LinearMap.BilinForm ℝ V}
    {J₀ : Module.End ℝ V}
    (hJ : IsCompatibleHodge Ω J₀) {g : ℕ} {lyap : Fin (2 * g) → ℝ}
    (hanti : StrictAnti lyap) (hsym : ∀ i : Fin (2 * g), lyap i.rev = -lyap i)
    {M : ℕ → Module.End ℝ V} (hM : ∀ k u v, Ω (M k u) (M k v) = Ω u v)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {F : Fin (2 * g + 1) → Submodule ℝ V} (hFlast : F (Fin.last (2 * g)) = ⊥)
    (hlyap : ∀ (i : Fin (2 * g)) (v : V), v ∈ F i.castSucc → v ∉ F i.succ →
      Tendsto (fun k ↦ (t k)⁻¹ * Real.log (hodgeNorm Ω J₀ (M k v))) atTop (𝓝 (lyap i)))
    (k : Fin (2 * g + 1)) (u v : V) (hu : u ∈ F k) (hv : v ∈ F ⟨2 * g - k.1, by omega⟩) :
    Ω u v = 0 := by
  classical
  by_contra hne
  have hu0 : u ≠ 0 := fun h ↦ hne (by simp [h])
  have hv0 : v ≠ 0 := fun h ↦ hne (by simp [h])
  have hex_idx : ∀ {w : V} {m : Fin (2 * g + 1)}, w ≠ 0 → w ∈ F m →
      ∃ i : Fin (2 * g), m.1 ≤ i.1 ∧ w ∈ F i.castSucc ∧ w ∉ F i.succ := by
    intro w m hw0 hwm
    have hnot : ¬ w ∈ F (Fin.last (2 * g)) := by rw [hFlast]; exact hw0
    let S : Finset (Fin (2 * g + 1)) := Finset.univ.filter fun r ↦ w ∈ F r
    have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hwm⟩⟩
    let rmax := S.max' hSne
    have hrmax_mem : w ∈ F rmax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hm_le : m ≤ rmax :=
      Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hwm⟩)
    have hr_lt : rmax.1 < 2 * g := by
      by_contra hge
      have heq : rmax = Fin.last (2 * g) := Fin.ext (by simp [Fin.val_last]; omega)
      exact hnot (heq ▸ hrmax_mem)
    refine ⟨⟨rmax.1, hr_lt⟩, hm_le, hrmax_mem, ?_⟩
    intro hsucc
    have hle : (⟨rmax.1, hr_lt⟩ : Fin (2 * g)).succ ≤ rmax :=
      Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩)
    have : rmax.1 + 1 ≤ rmax.1 := hle
    omega
  obtain ⟨i, hki, hui, hui'⟩ := hex_idx hu0 hu
  obtain ⟨j, hkj, hvj, hvj'⟩ := hex_idx hv0 hv
  have hsum_neg : lyap i + lyap j < 0 := by
    have hij : j.rev < i := by
      have hkj' : 2 * g - k.1 ≤ j.1 := hkj
      rw [Fin.lt_def, Fin.val_rev]; omega
    have hlt := hanti hij
    rw [hsym j] at hlt
    linarith
  have hlim_u := hlyap i u hui hui'
  have hlim_v := hlyap j v hvj hvj'
  have hlim_sum : Tendsto (fun n ↦ (t n)⁻¹ * Real.log (hodgeNorm Ω J₀ (M n u)) +
      (t n)⁻¹ * Real.log (hodgeNorm Ω J₀ (M n v))) atTop (𝓝 (lyap i + lyap j)) :=
    hlim_u.add hlim_v
  have hlim_const : Tendsto (fun n ↦ (t n)⁻¹ * Real.log |Ω u v|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
    simpa using h0.mul_const (Real.log |Ω u v|)
  have hle_ev : ∀ᶠ n in atTop, (t n)⁻¹ * Real.log |Ω u v| ≤
      (t n)⁻¹ * Real.log (hodgeNorm Ω J₀ (M n u)) +
      (t n)⁻¹ * Real.log (hodgeNorm Ω J₀ (M n v)) := by
    filter_upwards [ht.eventually_gt_atTop 0] with n htn
    have habs_pos : 0 < |Ω u v| := abs_pos.mpr hne
    have hbd : |Ω u v| ≤ hodgeNorm Ω J₀ (M n u) * hodgeNorm Ω J₀ (M n v) := by
      rw [← hM n u v]
      exact abs_bilin_le_hodgeNorm_mul hJ (M n u) (M n v)
    have hMu_pos : 0 < hodgeNorm Ω J₀ (M n u) := by
      apply hodgeNorm_pos_of_ne_zero hJ
      intro h0
      have := hM n u v; rw [h0, map_zero, LinearMap.zero_apply] at this
      exact hne this.symm
    have hMv_pos : 0 < hodgeNorm Ω J₀ (M n v) := by
      apply hodgeNorm_pos_of_ne_zero hJ
      intro h0
      have := hM n u v; rw [h0, map_zero] at this
      exact hne this.symm
    have hlog := Real.log_le_log habs_pos hbd
    rw [Real.log_mul hMu_pos.ne' hMv_pos.ne'] at hlog
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr htn.le)
  have h0_le : (0 : ℝ) ≤ lyap i + lyap j := le_of_tendsto_of_tendsto hlim_const hlim_sum hle_ev
  linarith

end SymplecticLinearAlgebra

section OrbitSuspensionReduction

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Bijection `P × ℝ ≃ (𝒜 → ℝ)` sending `(ℓ, 0) ↦ ℓ` on the positive cone
`P = {ℓ : 𝒜 → ℝ // IsPosLengthVec ℓ}`, whenever `2 ≤ Fintype.card 𝒜`. -/
theorem exists_posCone_prod_real_equiv (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ Ψ : {ℓ : 𝒜 → ℝ // IsPosLengthVec ℓ} × ℝ ≃ (𝒜 → ℝ),
      ∀ (ℓ : 𝒜 → ℝ) (hℓ : IsPosLengthVec ℓ), Ψ (⟨ℓ, hℓ⟩, 0) = ℓ := by
  classical
  let m := Fintype.card 𝒜
  let e𝒜 : 𝒜 ≃ Fin m := Fintype.equivFin 𝒜
  let eFun : (𝒜 → ℝ) ≃ (Fin m → ℝ) := Equiv.arrowCongr e𝒜 (Equiv.refl ℝ)
  let P0 := {ℓ : Fin m → ℝ // IsPosLengthVec ℓ}
  let Pc0 := {ℓ : Fin m → ℝ // ¬ IsPosLengthVec ℓ}
  let Rnz := {t : ℝ // t ≠ 0}
  have hpos_equiv : P0 ≃ (Fin m → ℝ) :=
    { toFun := fun p i ↦ Real.log (p.1 i)
      invFun := fun v ↦ ⟨fun i ↦ Real.exp (v i), fun i ↦ Real.exp_pos (v i)⟩
      left_inv := fun p ↦ Subtype.ext (funext fun i ↦ Real.exp_log (p.2 i))
      right_inv := fun v ↦ funext fun i ↦ Real.log_exp (v i) }
  have hcard_fun : #(Fin m → ℝ) = 𝔠 := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.mk_fintype, Fintype.card_fin]
    have hpow : ∀ k : ℕ, 0 < k → (𝔠 : Cardinal.{0}) ^ (k : Cardinal.{0}) = 𝔠 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          rw [Nat.cast_add, Nat.cast_one, Cardinal.power_add, Cardinal.power_one,
            ih (Nat.succ_pos k'), Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
    simp only [Cardinal.lift_id]
    exact hpow m (by omega)
  have hcard_P0 : #P0 = 𝔠 := (Cardinal.mk_congr hpos_equiv).trans hcard_fun
  have hcard_Rnz : #Rnz = 𝔠 := by
    apply le_antisymm
    · calc #Rnz ≤ #ℝ := Cardinal.mk_subtype_le _
        _ = 𝔠 := Cardinal.mk_real
    · rw [← Cardinal.mk_real]
      refine Cardinal.mk_le_of_injective (f := fun t : ℝ ↦
        ⟨if 0 ≤ t then t + 1 else t, by split_ifs <;> linarith⟩) ?_
      intro s t hst
      have hv := congrArg Subtype.val hst
      dsimp only at hv
      split_ifs at hv <;> linarith
  have hcard_Pc0 : #Pc0 = 𝔠 := by
    apply le_antisymm
    · exact (Cardinal.mk_subtype_le _).trans hcard_fun.le
    · rw [← Cardinal.mk_real]
      refine Cardinal.mk_le_of_injective (f := fun r : ℝ ↦
        ⟨fun i : Fin m ↦ if i.1 = 0 then -1 else r, fun hpos ↦ by
          have := hpos ⟨0, by omega⟩; simp at this; linarith⟩) ?_
      intro r₁ r₂ hr
      have hv := congrFun (congrArg Subtype.val hr) ⟨1, by omega⟩
      simpa using hv
  have hcard_eq : #(P0 × Rnz) = #Pc0 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hcard_P0, hcard_Rnz, hcard_Pc0,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  obtain ⟨θ0⟩ := Cardinal.eq.mp hcard_eq
  let Ψ0 : P0 × ℝ ≃ (Fin m → ℝ) :=
    { toFun := fun x ↦ if ht : x.2 = 0 then x.1.1 else (θ0 (x.1, ⟨x.2, ht⟩)).1
      invFun := fun ℓ ↦
        if hℓ : IsPosLengthVec ℓ then (⟨ℓ, hℓ⟩, 0)
        else ((θ0.symm ⟨ℓ, hℓ⟩).1, (θ0.symm ⟨ℓ, hℓ⟩).2.1)
      left_inv := by
        rintro ⟨p, t⟩
        dsimp only
        by_cases ht : t = 0
        · simp [ht, p.2]
        · have hnot : ¬ IsPosLengthVec (θ0 (p, ⟨t, ht⟩)).1 := (θ0 (p, ⟨t, ht⟩)).2
          simp only [ht, ↓reduceDIte, hnot]
          have hsym : θ0.symm ⟨(θ0 (p, ⟨t, ht⟩)).1, hnot⟩ = (p, ⟨t, ht⟩) :=
            θ0.symm_apply_apply (p, ⟨t, ht⟩)
          rw [hsym]
      right_inv := by
        intro ℓ
        dsimp only
        by_cases hℓ : IsPosLengthVec ℓ
        · simp [hℓ]
        · have ht : (θ0.symm ⟨ℓ, hℓ⟩).2.1 ≠ 0 := (θ0.symm ⟨ℓ, hℓ⟩).2.2
          simp only [hℓ, ↓reduceDIte, ht]
          have hpair :
              ((θ0.symm ⟨ℓ, hℓ⟩).1, (⟨(θ0.symm ⟨ℓ, hℓ⟩).2.1, ht⟩ : Rnz)) =
              θ0.symm ⟨ℓ, hℓ⟩ := Prod.ext rfl (Subtype.ext rfl)
          rw [hpair, θ0.apply_symm_apply] }
  let eP : {ℓ : 𝒜 → ℝ // IsPosLengthVec ℓ} ≃ P0 :=
    { toFun := fun p ↦ ⟨eFun p.1, fun i ↦ p.2 (e𝒜.symm i)⟩
      invFun := fun p ↦ ⟨eFun.symm p.1, fun a ↦ p.2 (e𝒜 a)⟩
      left_inv := fun p ↦ Subtype.ext (eFun.symm_apply_apply p.1)
      right_inv := fun p ↦ Subtype.ext (eFun.apply_symm_apply p.1) }
  let Ψ : {ℓ : 𝒜 → ℝ // IsPosLengthVec ℓ} × ℝ ≃ (𝒜 → ℝ) :=
    (Equiv.prodCongr eP (Equiv.refl ℝ)).trans (Ψ0.trans eFun.symm)
  refine ⟨Ψ, fun ℓ hℓ ↦ ?_⟩
  change eFun.symm (Ψ0 (eP ⟨ℓ, hℓ⟩, 0)) = ℓ
  simp [Ψ0, eP]

/-- Strict monotonicity of the return-time logarithm `t_n(ℓ) = log(|ℓ| / |ℓ^{(n)}|)` along an
infinitely Rauzy–Veech inducible orbit. -/
lemma log_ietTotalLength_ratio_strictMono [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) :
    StrictMono (fun n : ℕ ↦
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ))) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos_0 : 0 < ietTotalLength ℓ := hinf.1.ietTotalLength_pos
  have hpos_n : 0 < ietTotalLength (rauzyVeechLenIter n π ℓ) :=
    (hinf.isPosLengthVec hπ hm n).ietTotalLength_pos
  have hpos_succ : 0 < ietTotalLength (rauzyVeechLenIter (n + 1) π ℓ) :=
    (hinf.isPosLengthVec hπ hm (n + 1)).ietTotalLength_pos
  have hlt_len : ietTotalLength (rauzyVeechLenIter (n + 1) π ℓ) <
      ietTotalLength (rauzyVeechLenIter n π ℓ) := by
    rw [rauzyVeechLenIter_succ]
    have hstep := ietTotalLength_rauzyVeechStep (hinf.2 n)
    have hmin_pos :
        0 < min (rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)))
          (rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))) :=
      lt_min (hinf.isPosLengthVec hπ hm n _) (hinf.isPosLengthVec hπ hm n _)
    linarith
  exact Real.log_lt_log (div_pos hpos_0 hpos_n)
    (div_lt_div_of_pos_left hpos_0 hpos_succ hlt_len)

/-- Given a strictly increasing unbounded sequence `0 = t 0 < t 1 < ...`, every `s ≥ 0` lies in a
unique interval `[t k, t (k + 1))`. -/
private lemma exists_unique_interval_of_strictMono {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (hunb : Tendsto t atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    ∃ k : ℕ, t k ≤ s ∧ s < t (k + 1) := by
  classical
  have hex : ∃ n : ℕ, s < t n := (hunb.eventually_gt_atTop s).exists
  let n₀ := Nat.find hex
  have hn₀_spec : s < t n₀ := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have heq : n₀ = 0 := by omega
    rw [heq, ht0] at hn₀_spec
    linarith
  refine ⟨n₀ - 1, ?_, ?_⟩
  · have hnot : ¬ s < t (n₀ - 1) := Nat.find_min hex (by omega)
    exact not_lt.mp hnot
  · rwa [Nat.sub_add_cancel hn₀_pos]

/-- **Discrete-to-Continuous Symplectic Oseledets Reduction**: to prove the conclusion of
`Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum` on a `2 * g`-dimensional nondegenerate
symplectic space `(V, Ω)`, it suffices to produce a strictly decreasing symmetric spectrum `lyap`,
a compatible Hodge star `J₀`, and for Lebesgue-a.e. positive length vector `ℓ` a discrete
forward Oseledets filtration along all Rauzy–Veech return times to `π` whose return-time
logarithms grow unboundedly with consecutive ratio `t_{r_{k+1}} / t_{r_k} → 1`. -/
theorem forniAvilaViana_of_discrete_simple_flag [Nonempty 𝒜]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {Ω : LinearMap.BilinForm ℝ V} (hskew : ∀ u v, Ω u v = -Ω v u) (hnd : Ω.Nondegenerate)
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g : ℕ} (hg : 1 ≤ g) (hdim : Module.finrank ℝ V = 2 * g)
    (M_ret : ∀ (ℓ : 𝒜 → ℝ), IsInfinitelyRauzyInducible π ℓ → ∀ (n : ℕ),
      rauzyVeechPermIter n π ℓ = π → Module.End ℝ V)
    (hM_zero : ∀ ℓ hinf, M_ret ℓ hinf 0 (rauzyVeechPermIter_zero π ℓ) = LinearMap.id)
    (hM_symp : ∀ ℓ hinf n hret u v,
      Ω (M_ret ℓ hinf n hret u) (M_ret ℓ hinf n hret v) = Ω u v)
    (J₀ : Module.End ℝ V) (hJ₀ : IsCompatibleHodge Ω J₀)
    (lyap : Fin (2 * g) → ℝ) (hlyap_anti : StrictAnti lyap)
    (hlyap_sym : ∀ i : Fin (2 * g), lyap i.rev = -lyap i)
    (hdiscrete : ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      ∃ (hinf : IsInfinitelyRauzyInducible π ℓ) (r : ℕ → ℕ)
        (F : Fin (2 * g + 1) → Submodule ℝ V),
        r 0 = 0 ∧ StrictMono r ∧
        (∀ n, rauzyVeechPermIter n π ℓ = π ↔ ∃ k, r k = n) ∧
        Tendsto (fun k ↦
          Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
          atTop atTop ∧
        Tendsto (fun k ↦
          Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r (k + 1)) π ℓ)) /
          Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
          atTop (𝓝 1) ∧
        F 0 = ⊤ ∧ F (Fin.last (2 * g)) = ⊥ ∧ Antitone F ∧
        (∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1) ∧
        (∀ (i : Fin (2 * g)) (v : V), v ∈ F i.castSucc → v ∉ F i.succ →
          ∀ (hret_fn : ∀ k, rauzyVeechPermIter (r k) π ℓ = π),
          Tendsto (fun k ↦
            (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))⁻¹ *
            Real.log (hodgeNorm Ω J₀ (M_ret ℓ hinf (r k) (hret_fn k) v)))
            atTop (𝓝 (lyap i)))) :
    ∃ (φ : ℝ → (𝒜 → ℝ) → (𝒜 → ℝ))
      (J : Module.End ℝ V)
      (G : ℝ → (𝒜 → ℝ) → Module.End ℝ V)
      (lyap' : Fin (2 * g) → ℝ)
      (L : Fin (2 * g) → (𝒜 → ℝ) → Submodule ℝ V),
      IsCompatibleHodge Ω J ∧
      (∀ ℓ, φ 0 ℓ = ℓ) ∧
      (∀ s t ℓ, φ (s + t) ℓ = φ s (φ t ℓ)) ∧
      (∀ ℓ, G 0 ℓ = LinearMap.id) ∧
      (∀ s t ℓ, G (s + t) ℓ = (G s (φ t ℓ)).comp (G t ℓ)) ∧
      (∀ (t : ℝ) (ℓ : 𝒜 → ℝ) (u v : V), Ω (G t ℓ u) (G t ℓ v) = Ω u v) ∧
      (∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
        ∃ hinf : IsInfinitelyRauzyInducible π ℓ,
          (∀ (n : ℕ) (hret : rauzyVeechPermIter n π ℓ = π),
            G (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ))) ℓ =
              M_ret ℓ hinf n hret) ∧
          HasSimpleSymplecticOseledetsAt φ (fun _ ↦ Ω) (fun _ ↦ J) G ℓ lyap' L) := by
  classical
  let _ := hg
  obtain ⟨Ψ, hΨ0⟩ := exists_posCone_prod_real_equiv (𝒜 := 𝒜) hm
  let P := {ℓ : 𝒜 → ℝ // IsPosLengthVec ℓ}
  let Good : P → Prop := fun p ↦
    ∃ (hinf : IsInfinitelyRauzyInducible π p.1) (r : ℕ → ℕ)
      (F : Fin (2 * g + 1) → Submodule ℝ V),
      r 0 = 0 ∧ StrictMono r ∧
      (∀ n, rauzyVeechPermIter n π p.1 = π ↔ ∃ k, r k = n) ∧
      Tendsto (fun k ↦
        Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter (r k) π p.1)))
        atTop atTop ∧
      Tendsto (fun k ↦
        Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter (r (k + 1)) π p.1)) /
        Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter (r k) π p.1)))
        atTop (𝓝 1) ∧
      F 0 = ⊤ ∧ F (Fin.last (2 * g)) = ⊥ ∧ Antitone F ∧
      (∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1) ∧
      (∀ (i : Fin (2 * g)) (v : V), v ∈ F i.castSucc → v ∉ F i.succ →
        ∀ (hret_fn : ∀ k, rauzyVeechPermIter (r k) π p.1 = π),
        Tendsto (fun k ↦
          (Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter (r k) π p.1)))⁻¹ *
          Real.log (hodgeNorm Ω J₀ (M_ret p.1 hinf (r k) (hret_fn k) v)))
          atTop (𝓝 (lyap i)))
  have hex_orbit : ∀ p : P,
      ∃ (M : ℝ → Module.End ℝ V) (b : Module.Basis (Fin (2 * g)) ℝ V),
      M 0 = LinearMap.id ∧
      (∀ t u v, Ω (M t u) (M t v) = Ω u v) ∧
      (Good p → ∃ hinf : IsInfinitelyRauzyInducible π p.1,
        (∀ (n : ℕ) (hret : rauzyVeechPermIter n π p.1 = π),
          M (Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter n π p.1))) =
            M_ret p.1 hinf n hret) ∧
        (∀ (i : Fin (2 * g)) (v : V), v ∈ Submodule.span ℝ {b i} → v ≠ 0 →
          Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm Ω J₀ (M t v)))
            atTop (𝓝 (lyap i)) ∧
          Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (hodgeNorm Ω J₀ (M t v)))
            atBot (𝓝 (lyap i)))) := by
    intro p
    by_cases hG : Good p
    · rcases hG with ⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_unb, ht_ratio,
        hF0, hFlast, hFanti, hFdim, hFlyap⟩
      have hret_fn : ∀ k, rauzyVeechPermIter (r k) π p.1 = π := fun k ↦
        (hr_iff (r k)).mpr ⟨k, rfl⟩
      let tseq : ℕ → ℝ := fun k ↦
        Real.log (ietTotalLength p.1 / ietTotalLength (rauzyVeechLenIter (r k) π p.1))
      have htseq0 : tseq 0 = 0 := by
        simp [tseq, hr0]
      have htseq_mono : StrictMono tseq :=
        (log_ietTotalLength_ratio_strictMono hπ hm hinf).comp hr_mono
      have hForth : ∀ (k : Fin (2 * g + 1)) (u v : V),
          u ∈ F k → v ∈ F ⟨2 * g - k.1, by omega⟩ → Ω u v = 0 :=
        symplectic_flag_orthogonal_of_lyap hJ₀ hlyap_anti hlyap_sym
          (fun k u v ↦ hM_symp p.1 hinf (r k) (hret_fn k) u v) ht_unb hFlast
          (fun i v hv hv' ↦ hFlyap i v hv hv' hret_fn)
      obtain ⟨b, hb_flag, hb_orth, _⟩ :=
        exists_flag_symplecticBasis hskew hnd hdim F hF0 hFlast hFanti hFdim hForth
      let kOf : ∀ s : ℝ, 0 ≤ s → ℕ := fun s hs ↦
        Classical.choose (exists_unique_interval_of_strictMono htseq0 ht_unb hs)
      have hkOf_spec : ∀ s (hs : 0 ≤ s),
          tseq (kOf s hs) ≤ s ∧ s < tseq (kOf s hs + 1) := fun s hs ↦
        Classical.choose_spec (exists_unique_interval_of_strictMono htseq0 ht_unb hs)
      have hkOf_eq : ∀ k (hs : 0 ≤ tseq k), kOf (tseq k) hs = k := by
        intro k hs
        have hsp := hkOf_spec (tseq k) hs
        have h1 : kOf (tseq k) hs ≤ k := by
          by_contra hgt
          have : tseq k < tseq (kOf (tseq k) hs) := htseq_mono (by omega)
          linarith [hsp.1]
        have h2 : k < kOf (tseq k) hs + 1 := by
          by_contra hge
          have : tseq (kOf (tseq k) hs + 1) ≤ tseq k := htseq_mono.monotone (by omega)
          linarith [hsp.2]
        omega
      let Mneg : ℝ → Module.End ℝ V := fun t ↦
        b.constr ℝ fun i ↦ Real.exp (t * lyap i) • b i
      have hMneg_b : ∀ t i, Mneg t (b i) = Real.exp (t * lyap i) • b i := fun t i ↦ by
        simp [Mneg]
      have hMneg_symp : ∀ t u v, Ω (Mneg t u) (Mneg t v) = Ω u v := by
        intro t u v
        rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [hMneg_b, hMneg_b, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases hij : j = i.rev
        · subst hij
          rw [hlyap_sym i]
          have hexp : Real.exp (t * -lyap i) * Real.exp (t * lyap i) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc Real.exp (t * -lyap i) * (Real.exp (t * lyap i) * Ω (b i) (b i.rev))
              = (Real.exp (t * -lyap i) * Real.exp (t * lyap i)) * Ω (b i) (b i.rev) := by ring
            _ = Ω (b i) (b i.rev) := by rw [hexp, one_mul]
        · rw [hb_orth i j hij, mul_zero, mul_zero]
      let M : ℝ → Module.End ℝ V := fun t ↦
        if ht : 0 ≤ t then M_ret p.1 hinf (r (kOf t ht)) (hret_fn (kOf t ht))
        else Mneg t
      have hM0 : M 0 = LinearMap.id := by
        have h0le : (0 : ℝ) ≤ 0 := le_refl 0
        have hk0 : kOf 0 h0le = 0 := by simpa [htseq0] using hkOf_eq 0 (by rw [htseq0])
        simp only [M, h0le, ↓reduceDIte, hk0]
        convert hM_zero p.1 hinf using 2
      have hMsymp : ∀ t u v, Ω (M t u) (M t v) = Ω u v := by
        intro t u v
        dsimp only [M]
        split_ifs with ht
        · exact hM_symp p.1 hinf _ _ u v
        · exact hMneg_symp t u v
      refine ⟨M, b, hM0, hMsymp, fun _ ↦ ⟨hinf, ?_, ?_⟩⟩
      · intro n hret
        obtain ⟨k, rfl⟩ := (hr_iff n).mp hret
        have hs : 0 ≤ tseq k := htseq0 ▸ htseq_mono.monotone (Nat.zero_le k)
        change M (tseq k) = M_ret p.1 hinf (r k) hret
        simp only [M, hs, ↓reduceDIte, hkOf_eq k hs]
      · intro i v hv hv0
        rw [Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, rfl⟩
        have hc : c ≠ 0 := fun h ↦ hv0 (by simp [h])
        have hbi_ne : b i ≠ 0 := b.ne_zero i
        have hcv_mem : c • b i ∈ F i.castSucc := (F i.castSucc).smul_mem c (hb_flag i).1
        have hcv_not : c • b i ∉ F i.succ := fun h ↦
          (hb_flag i).2 (by simpa [inv_smul_smul₀ hc] using (F i.succ).smul_mem c⁻¹ h)
        constructor
        · have hlim_k := hFlyap i (c • b i) hcv_mem hcv_not hret_fn
          have hk_tendsto :
              Tendsto (fun t : ℝ ↦ if ht : 0 ≤ t then kOf t ht else 0) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro N
            refine ⟨tseq N, fun t ht ↦ ?_⟩
            have h0le : 0 ≤ t := le_trans (htseq0 ▸ htseq_mono.monotone (Nat.zero_le N)) ht
            simp only [h0le, ↓reduceDIte]
            by_contra hlt
            push Not at hlt
            have hsp := (hkOf_spec t h0le).2
            have hle : tseq (kOf t h0le + 1) ≤ tseq N := htseq_mono.monotone (by omega)
            linarith
          have hratio_t : Tendsto (fun t : ℝ ↦
              tseq (if ht : 0 ≤ t then kOf t ht else 0) / t) atTop (𝓝 1) := by
            have hinv_ratio : Tendsto (fun k ↦ tseq k / tseq (k + 1)) atTop (𝓝 1) := by
              have hinv := ht_ratio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
              rw [inv_one] at hinv
              exact hinv.congr fun k ↦ inv_div (tseq (k + 1)) (tseq k)
            have hlower : Tendsto (fun t : ℝ ↦
                tseq (if ht : 0 ≤ t then kOf t ht else 0) /
                tseq ((if ht : 0 ≤ t then kOf t ht else 0) + 1)) atTop (𝓝 1) :=
              hinv_ratio.comp hk_tendsto
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
            · filter_upwards [eventually_gt_atTop (tseq 1)] with t ht
              have h1pos : 0 < tseq 1 := htseq0 ▸ htseq_mono (by omega : 0 < 1)
              have h0le : 0 ≤ t := le_trans h1pos.le ht.le
              simp only [h0le, ↓reduceDIte]
              have hsp := hkOf_spec t h0le
              have hk1 : 1 ≤ kOf t h0le := by
                by_contra hlt
                have hk0 : kOf t h0le = 0 := by omega
                rw [hk0] at hsp; linarith [hsp.2]
              have htk_pos : 0 < tseq (kOf t h0le) :=
                htseq0 ▸ htseq_mono (by omega : 0 < kOf t h0le)
              exact div_le_div_of_nonneg_left htk_pos.le (lt_trans h1pos ht) hsp.2.le
            · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
              simp only [ht.le, ↓reduceDIte]
              exact (div_le_one ht).mpr (hkOf_spec t ht.le).1
          have hcomp : Tendsto (fun t : ℝ ↦
              (tseq (if ht : 0 ≤ t then kOf t ht else 0))⁻¹ *
              Real.log (hodgeNorm Ω J₀ (M_ret p.1 hinf
                (r (if ht : 0 ≤ t then kOf t ht else 0))
                (hret_fn (if ht : 0 ≤ t then kOf t ht else 0)) (c • b i))))
              atTop (𝓝 (lyap i)) := hlim_k.comp hk_tendsto
          have hprod : Tendsto (fun t : ℝ ↦
              (tseq (if ht : 0 ≤ t then kOf t ht else 0) / t) *
              ((tseq (if ht : 0 ≤ t then kOf t ht else 0))⁻¹ *
              Real.log (hodgeNorm Ω J₀ (M_ret p.1 hinf
                (r (if ht : 0 ≤ t then kOf t ht else 0))
                (hret_fn (if ht : 0 ≤ t then kOf t ht else 0)) (c • b i)))))
              atTop (𝓝 (1 * lyap i)) := hratio_t.mul hcomp
          rw [one_mul] at hprod
          refine hprod.congr' ?_
          filter_upwards [eventually_gt_atTop (tseq 1)] with t ht
          have h1pos : 0 < tseq 1 := htseq0 ▸ htseq_mono (by omega : 0 < 1)
          have h0le : 0 ≤ t := le_trans h1pos.le ht.le
          have hk1 : 1 ≤ kOf t h0le := by
            by_contra hlt
            have hk0 : kOf t h0le = 0 := by omega
            have hsp := (hkOf_spec t h0le).2
            rw [hk0] at hsp; linarith
          have htk_ne : tseq (kOf t h0le) ≠ 0 :=
            (htseq0 ▸ htseq_mono (by omega : 0 < kOf t h0le)).ne'
          simp only [h0le, ↓reduceDIte, M]
          field_simp [htk_ne]
        · have hpos_norm : 0 < |c| * hodgeNorm Ω J₀ (b i) :=
            mul_pos (abs_pos.mpr hc) (hodgeNorm_pos_of_ne_zero hJ₀ hbi_ne)
          have hlim : Tendsto (fun t : ℝ ↦
              lyap i + t⁻¹ * Real.log (|c| * hodgeNorm Ω J₀ (b i)))
              atBot (𝓝 (lyap i + 0 * Real.log (|c| * hodgeNorm Ω J₀ (b i)))) :=
            tendsto_const_nhds.add (tendsto_inv_atBot_zero.mul_const _)
          rw [zero_mul, add_zero] at hlim
          refine hlim.congr' ?_
          filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
          have hnot : ¬ (0 : ℝ) ≤ t := not_le.mpr ht
          simp only [M, hnot, ↓reduceDIte, map_smul, hMneg_b, smul_smul, hodgeNorm_smul,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hrearr : |c| * Real.exp (t * lyap i) * hodgeNorm Ω J₀ (b i) =
              Real.exp (t * lyap i) * (|c| * hodgeNorm Ω J₀ (b i)) := by ring
          rw [hrearr, Real.log_mul (Real.exp_pos _).ne' hpos_norm.ne', Real.log_exp,
            mul_add, inv_mul_cancel_left₀ ht.ne]
    · obtain ⟨b, _, _⟩ := exists_symplecticBasis hskew hnd hdim
      exact ⟨fun _ ↦ LinearMap.id, b, rfl, fun _ _ _ ↦ rfl, fun h ↦ (hG h).elim⟩
  choose M_p b_p hM_p0 hM_psymp hM_pgood using hex_orbit
  let φ : ℝ → (𝒜 → ℝ) → (𝒜 → ℝ) := fun s x ↦
    let pt := Ψ.symm x
    Ψ (pt.1, pt.2 + s)
  have hφ_Ψ : ∀ s (p : P) (t : ℝ), φ s (Ψ (p, t)) = Ψ (p, t + s) := fun s p t ↦ by
    simp [φ]
  have hφ0 : ∀ x, φ 0 x = x := fun x ↦ by
    obtain ⟨⟨p, t⟩, rfl⟩ := Ψ.surjective x
    simp [hφ_Ψ]
  have hφ_add : ∀ s t x, φ (s + t) x = φ s (φ t x) := fun s t x ↦ by
    obtain ⟨⟨p, u⟩, rfl⟩ := Ψ.surjective x
    simp [hφ_Ψ, add_assoc, add_comm s t]
  let E_p : ∀ (p : P) (t : ℝ), V ≃ₗ[ℝ] V := fun p t ↦
    symplecticEquiv hnd (hM_psymp p t)
  let G : ℝ → (𝒜 → ℝ) → Module.End ℝ V := fun s x ↦
    let pt := Ψ.symm x
    (M_p pt.1 (pt.2 + s)).comp (E_p pt.1 pt.2).symm.toLinearMap
  have hG_Ψ : ∀ s (p : P) (t : ℝ), G s (Ψ (p, t)) =
      (M_p p (t + s)).comp (E_p p t).symm.toLinearMap := fun s p t ↦ by
    simp [G]
  have hG0 : ∀ x, G 0 x = LinearMap.id := fun x ↦ by
    obtain ⟨⟨p, t⟩, rfl⟩ := Ψ.surjective x
    ext u
    rw [hG_Ψ, add_zero, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← symplecticEquiv_apply hnd (hM_psymp p t)]
    exact (E_p p t).apply_symm_apply u
  have hG_add : ∀ s t x, G (s + t) x = (G s (φ t x)).comp (G t x) := fun s t x ↦ by
    obtain ⟨⟨p, u⟩, rfl⟩ := Ψ.surjective x
    ext v
    rw [hφ_Ψ, hG_Ψ, hG_Ψ, hG_Ψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have heq : (E_p p (u + t)).symm (M_p p (u + t) ((E_p p u).symm v)) = (E_p p u).symm v :=
      (E_p p (u + t)).symm_apply_apply ((E_p p u).symm v)
    rw [heq, show u + (s + t) = u + t + s by ring]
  have hG_symp : ∀ t x u v, Ω (G t x u) (G t x v) = Ω u v := fun t x u v ↦ by
    obtain ⟨⟨p, s⟩, rfl⟩ := Ψ.surjective x
    rw [hG_Ψ, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      hM_psymp, symplecticEquiv_symm_preserves]
  have hG_pos : ∀ (s : ℝ) (p : P), G s p.1 = M_p p s := fun s p ↦ by
    have hp : p.1 = Ψ (p, 0) := (hΨ0 p.1 p.2).symm
    rw [hp, hG_Ψ, zero_add]
    ext u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hE0 : E_p p 0 = LinearEquiv.refl ℝ V := by
      ext v; exact congrArg (fun f : Module.End ℝ V ↦ f v) (hM_p0 p)
    rw [hE0]; rfl
  let L : Fin (2 * g) → (𝒜 → ℝ) → Submodule ℝ V := fun i x ↦
    let pt := Ψ.symm x
    (Submodule.span ℝ {b_p pt.1 i}).map (M_p pt.1 pt.2)
  have hL_Ψ : ∀ i (p : P) (t : ℝ),
      L i (Ψ (p, t)) = (Submodule.span ℝ {b_p p i}).map (M_p p t) := fun i p t ↦ by simp [L]
  have hL_pos : ∀ i (p : P), L i p.1 = Submodule.span ℝ {b_p p i} := fun i p ↦ by
    have hp : p.1 = Ψ (p, 0) := (hΨ0 p.1 p.2).symm
    rw [hp, hL_Ψ, hM_p0, Submodule.map_id]
  refine ⟨φ, J₀, G, lyap, L, hJ₀, hφ0, hφ_add, hG0, hG_add, hG_symp, ?_⟩
  have hpos_meas : MeasurableSet {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ} := by
    have heq : {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ} =
        ⋂ a : 𝒜, {ℓ : 𝒜 → ℝ | 0 < ℓ a} := by
      ext ℓ; rw [Set.mem_iInter]; rfl
    rw [heq]
    exact MeasurableSet.iInter fun a ↦
      (isOpen_lt continuous_const (continuous_apply a)).measurableSet
  rw [ae_restrict_iff' hpos_meas] at hdiscrete ⊢
  filter_upwards [hdiscrete] with ℓ hℓ_disc hℓ_pos
  let p : P := ⟨ℓ, hℓ_pos⟩
  have hGp : Good p := hℓ_disc hℓ_pos
  obtain ⟨hinf, hret_eq, hlim⟩ := hM_pgood p hGp
  have hLp : ∀ i, L i ℓ = Submodule.span ℝ {b_p p i} := fun i ↦ hL_pos i p
  have hGp_eq : ∀ s, G s ℓ = M_p p s := fun s ↦ hG_pos s p
  refine ⟨hinf, fun n hret ↦ ?_, ?_⟩
  · rw [hGp_eq, hret_eq n hret]
  · rw [hasSimpleSymplecticOseledetsAt_iff]
    refine ⟨hlyap_anti, hlyap_sym, ?_, ?_, ?_, ?_, ?_⟩
    · have hfn : (fun i : Fin (2 * g) ↦ L i ℓ) = fun i ↦ Submodule.span ℝ {b_p p i} :=
        funext hLp
      rw [hfn]
      exact (b_p p).linearIndependent.iSupIndep_span_singleton
    · have hfn : (fun i : Fin (2 * g) ↦ L i ℓ) = fun i ↦ Submodule.span ℝ {b_p p i} :=
        funext hLp
      rw [hfn, ← Submodule.span_iUnion]
      have : (⋃ i : Fin (2 * g), ({b_p p i} : Set V)) = Set.range (b_p p) := by ext x; simp
      rw [this, (b_p p).span_eq]
    · intro i
      rw [hLp i]
      exact finrank_span_singleton ((b_p p).ne_zero i)
    · intro t i
      have hp : ℓ = Ψ (p, 0) := (hΨ0 ℓ hℓ_pos).symm
      rw [hLp i, hGp_eq t, hp, hφ_Ψ, zero_add, hL_Ψ]
    · intro i v hv hv0
      rw [hLp i] at hv
      have hG_fn : ∀ t, G t ℓ v = M_p p t v := fun t ↦
        congrArg (fun f : Module.End ℝ V ↦ f v) (hGp_eq t)
      simpa only [hG_fn] using hlim i v hv hv0

end OrbitSuspensionReduction

end Dynamics
