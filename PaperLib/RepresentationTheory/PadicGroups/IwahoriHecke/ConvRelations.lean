module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CosetModule
public import TauCeti.NumberTheory.LocalField.Teichmuller

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Concrete Quadratic Relations and Single-Step Iwahori Convolution

Building on `PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.CosetModule`, this module
proves the degree formulas `(heckeConvCoset F ϖ s).degree = Nat.card 𝓀[F]`, the concrete finite and
affine reflection quadratic relations `(T_s + 1)(T_s - q) = 0` at `q = Nat.card 𝓀[F]`, and the
single-step length-increasing convolution laws `heckeConvT_simpleFiniteRefl_mul_of_conj_mem` and
`heckeConvT_affineRefl_mul_of_conj_mem` in `PadicGroups.IwahoriConvHecke F n R` via the faithful
right action on `LeftCosetModule`.
-/

@[expose] public section

namespace PadicGroups

open ValuativeRel IsLocalRing DoubleCoset
open scoped Pointwise HeckeCosetModule

/-! ### 2. Reflection Orbit Degrees and Concrete Quadratic Relations -/

section QuadraticRelations

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Upper-triangular integral transvections lie in `iwahoriSubgroup F n`. -/
theorem glTransv_mem_iwahoriSubgroup_of_lt {n : ℕ} {i j : Fin n}
    (hij_lt : i < j) (c : 𝒪[F]) :
    glTransv F i j hij_lt.ne c ∈ iwahoriSubgroup F n := by
  rw [glTransv_def]
  have hint : TauCeti.transvectionUnit hij_lt.ne (c : F) =
      integralGLHom F n (TauCeti.transvectionUnit hij_lt.ne c) :=
    (TauCeti.map_transvectionUnit (algebraMap 𝒪[F] F) hij_lt.ne c).symm
  rw [mem_iwahoriSubgroup_iff_integral_and_valuation]
  refine ⟨⟨TauCeti.transvectionUnit hij_lt.ne c, hint.symm⟩, fun a b hba ↦ ?_⟩
  have hval : (TauCeti.transvectionUnit hij_lt.ne (c : F)).1 a b = 0 := by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
    have hab : a ≠ b := hba.ne'
    have hai : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij_lt hba
    simp [hab, hai]
  rw [hval, map_zero]
  exact zero_lt_one

/-- Lowest-alcove affine root transvections `1 + c ϖ E_{n-1, 0}` lie in `iwahoriSubgroup F n` for
every uniformizer `ϖ`. -/
theorem glAffineRootTransv_mem_iwahoriSubgroup {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} (hn : 2 ≤ n) (c : 𝒪[F]) :
    glAffineRootTransv F ϖ hn c ∈ iwahoriSubgroup F n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [← heckeConv_omegaShift_conj_glTransv_zero F ϖ hn c]
  have hnorm := (Subgroup.mem_normalizer_iff.mp
    (heckeConv_monomialGL_omegaShift_mem_normalizer F hϖ n))
    (glTransv F ⟨0, by omega⟩ ⟨1, by omega⟩
      (Fin.ne_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one)) c)
  exact hnorm.mp (glTransv_mem_iwahoriSubgroup_of_lt F
    (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one) c)

private theorem maximalIdeal_transvection_mem_iwahoriSubgroup {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) {m : 𝒪[F]} (hm : m ∈ 𝓂[F]) :
    TauCeti.transvectionUnit hij (m : F) ∈ iwahoriSubgroup F n := by
  have hint : TauCeti.transvectionUnit hij (m : F) =
      integralGLHom F n (TauCeti.transvectionUnit hij m) :=
    (TauCeti.map_transvectionUnit (algebraMap 𝒪[F] F) hij m).symm
  rw [mem_iwahoriSubgroup_iff_integral_and_valuation]
  refine ⟨⟨TauCeti.transvectionUnit hij m, hint.symm⟩, fun a b hba ↦ ?_⟩
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
  have hab : a ≠ b := hba.ne'
  simp only [Matrix.add_apply, Matrix.one_apply_ne hab, zero_add, Matrix.single_apply]
  split_ifs with hpair
  · exact (valuation F).mem_maximalIdeal_iff.mp hm
  · rw [map_zero]
    exact zero_lt_one

private noncomputable def rootLiftTransv {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (x : 𝓀[F]) : Matrix.GeneralLinearGroup (Fin n) F :=
  glTransv F i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Nat.lt_succ_self i.val))
    (TauCeti.teichmullerLift F x)

private theorem rootLiftTransv_mem_iwahori {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (x : 𝓀[F]) :
    rootLiftTransv F i hi x ∈ iwahoriSubgroup F n :=
  glTransv_mem_iwahoriSubgroup_of_lt F (show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self i.val)
    (TauCeti.teichmullerLift F x)

private theorem monomialGL_simpleFiniteRefl_eq {K : Type*} [Field K] (ϖ : Kˣ)
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    monomialGL ϖ (simpleFiniteRefl i hi) =
      TauCeti.permutationGL (Equiv.swap i ⟨i.val + 1, hi⟩) := by
  rw [heckeConv_monomialGL_apply_eq]
  have hd : (fun k : Fin n ↦ ϖ ^ ((simpleFiniteRefl i hi).coweight k)) = 1 := by
    funext k
    exact zpow_zero ϖ
  rw [hd, map_one, one_mul]
  rfl

private theorem swap_adj_order_of_ne {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {a d : Fin n} (hda : d < a) (hne : ¬ (a = ⟨i.val + 1, hi⟩ ∧ d = i)) :
    Equiv.swap i ⟨i.val + 1, hi⟩ d < Equiv.swap i ⟨i.val + 1, hi⟩ a := by
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hdav : d.val < a.val := hda
  rw [Fin.lt_def]
  by_cases hdi : d = i
  · subst hdi
    have haj : a ≠ j := fun h ↦ hne ⟨h, rfl⟩
    have hai : a ≠ d := hda.ne'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj]
    have hjv : j.val = d.val + 1 := rfl
    have hav : a.val ≠ j.val := fun h ↦ haj (Fin.ext h)
    omega
  · by_cases hdj : d = j
    · subst hdj
      have hai : a ≠ i := by
        intro h
        subst h
        dsimp [j] at hdav
        omega
      have haj : a ≠ j := hda.ne'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai haj]
      dsimp [j] at hdav
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hdi hdj]
      by_cases hai : a = i
      · subst hai
        rw [Equiv.swap_apply_left]
        dsimp [j]
        omega
      · by_cases haj : a = j
        · subst haj
          rw [Equiv.swap_apply_right]
          have hdiv : d.val ≠ i.val := fun h ↦ hdi (Fin.ext h)
          dsimp [j] at hdav
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
          exact hdav

private noncomputable def simpleReflOrbitMap (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (β : Matrix.GeneralLinearGroup (Fin n) F) (x : 𝓀[F]) :
    HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) ⊥ (iwahoriSubgroup F n) :=
  HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
    ⟨β * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi), Submonoid.mem_top _⟩

private theorem simpleReflOrbitMap_injective (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (β : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (simpleReflOrbitMap F ϖ i hi β) := by
  intro x y hxy
  unfold simpleReflOrbitMap at hxy
  rw [HeckeCoset.mk_bot_eq_mk_bot] at hxy
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  set s := TauCeti.permutationGL (k := F) (Equiv.swap i j)
  rw [monomialGL_simpleFiniteRefl_eq ϖ i hi] at hxy
  change (β * rootLiftTransv F i hi x * s)⁻¹ * (β * rootLiftTransv F i hi y * s) ∈
    iwahoriSubgroup F n at hxy
  have hsimp : (β * rootLiftTransv F i hi x * s)⁻¹ * (β * rootLiftTransv F i hi y * s) =
      s⁻¹ * ((rootLiftTransv F i hi x)⁻¹ * rootLiftTransv F i hi y) * s := by
    group
  rw [hsimp] at hxy
  set diff : 𝒪[F] := TauCeti.teichmullerLift F y - TauCeti.teichmullerLift F x
  have htransv : (rootLiftTransv F i hi x)⁻¹ * rootLiftTransv F i hi y =
      TauCeti.transvectionUnit hij (diff : F) := by
    unfold rootLiftTransv
    rw [glTransv_def, glTransv_def]
    rw [TauCeti.transvectionUnit_inv, ← TauCeti.transvectionUnit_add]
    congr 1
    dsimp only [diff]
    push_cast
    ring
  rw [htransv, TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL] at hxy
  have hlow :=
    ((mem_iwahoriSubgroup_iff_integral_and_valuation F _).mp hxy).2 j i (Nat.lt_succ_self i.val)
  have hentry :
      (TauCeti.transvectionUnit ((Equiv.swap i j).symm.injective.ne hij) (diff : F)).1 j i =
        (diff : F) := by
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single]
    simp [hij.symm]
  rw [hentry] at hlow
  have hmax : diff ∈ 𝓂[F] := (valuation F).mem_maximalIdeal_iff.mpr hlow
  have hres0 : IsLocalRing.residue 𝒪[F] diff = 0 :=
    (IsLocalRing.residue_eq_zero_iff diff).mpr hmax
  simp only [diff, map_sub, TauCeti.residue_teichmullerLift, sub_eq_zero] at hres0
  exact hres0.symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem single_mul_matrix_apply {n : ℕ} (i j a d : Fin n) (c : F)
    (M : Matrix (Fin n) (Fin n) F) :
    (Matrix.single i j c * M) a d = if a = i then c * M j d else 0 := by
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hjk : j ≠ k := hkj.symm
      simp [hjk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp only [hai, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hia : i ≠ a := Ne.symm hai
    simp [hia]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem matrix_mul_single_apply {n : ℕ} (i j a d : Fin n) (c : F)
    (M : Matrix (Fin n) (Fin n) F) :
    (M * Matrix.single i j c) a d = if d = j then M a i * c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hdj : d = j
  · subst hdj
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hdj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hjd : j ≠ d := Ne.symm hdj
    simp [hjd]

private theorem smulOrbit_simpleFiniteRefl_eq (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    [Fintype 𝓀[F]] [DecidableEq (HeckeCoset ⊤ ⊥ (iwahoriSubgroup F n))]
    (β : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))) :
    HeckeCoset.smulOrbit (iwahoriSubgroup F n)
        ⟨monomialGL ϖ (simpleFiniteRefl i hi), Submonoid.mem_top _⟩ β =
      Finset.univ.image
        (simpleReflOrbitMap F ϖ i hi (β : Matrix.GeneralLinearGroup (Fin n) F)) := by
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  set s := TauCeti.permutationGL (k := F) (Equiv.swap i j)
  have hs_eq : monomialGL ϖ (simpleFiniteRefl i hi) = s :=
    monomialGL_simpleFiniteRefl_eq ϖ i hi
  have hs_int : s ∈ integralGLSubgroup F n :=
    ⟨TauCeti.permutationGL (Equiv.swap i j),
      TauCeti.map_permutationGL (algebraMap 𝒪[F] F) (Equiv.swap i j)⟩
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    have hmemDC : (β : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ * (q.rep : _) ∈
        DoubleCoset.doubleCoset s (iwahoriSubgroup F n : Set _) (iwahoriSubgroup F n) := by
      have hq' : HeckeCoset.mk ⊥ (iwahoriSubgroup F n) q.rep ∈
          HeckeCoset.smulOrbit (iwahoriSubgroup F n)
            ⟨monomialGL ϖ (simpleFiniteRefl i hi), Submonoid.mem_top _⟩ β := by
        rwa [HeckeCoset.mk_rep]
      rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, hs_eq] at hq'
      exact hq'
    obtain ⟨b, hb, b', hb', hprod⟩ := DoubleCoset.mem_doubleCoset.mp hmemDC
    obtain ⟨b₀, hb₀_eq⟩ := iwahoriSubgroup_le_integralGLSubgroup F n hb
    have hb₀_iw : b₀ ∈ iwahoriIntSubgroup F n :=
      (integralGLHom_mem_iwahoriSubgroup_iff F b₀).mp (hb₀_eq ▸ hb)
    have hb_low := ((mem_iwahoriSubgroup_iff_integral_and_valuation F b).mp hb).2
    let b_res : TauCeti.upperTriangularGroup (Fin n) 𝓀[F] := ⟨residueGLHom F n b₀, hb₀_iw⟩
    have hdiag_unit : ((TauCeti.UpperTriangularGroup.diag b_res j : 𝓀[F]ˣ) : 𝓀[F]) =
        IsLocalRing.residue 𝒪[F] (b₀.1 j j) :=
      TauCeti.UpperTriangularGroup.diag_apply_val b_res j
    have hres_ne : IsLocalRing.residue 𝒪[F] (b₀.1 j j) ≠ 0 := by
      rw [← hdiag_unit]
      exact Units.ne_zero _
    set x : 𝓀[F] := IsLocalRing.residue 𝒪[F] (b₀.1 i j) / IsLocalRing.residue 𝒪[F] (b₀.1 j j)
    refine ⟨x, ?_⟩
    conv_rhs => rw [← HeckeCoset.mk_rep q]
    unfold simpleReflOrbitMap
    rw [hs_eq, HeckeCoset.mk_bot_eq_mk_bot]
    change ((β : Matrix.GeneralLinearGroup (Fin n) F) * rootLiftTransv F i hi x * s)⁻¹ *
      (q.rep : Matrix.GeneralLinearGroup (Fin n) F) ∈ iwahoriSubgroup F n
    have hq_eq : (q.rep : Matrix.GeneralLinearGroup (Fin n) F) =
        (β : Matrix.GeneralLinearGroup (Fin n) F) * (b * s * b') := by
      rw [← hprod]
      group
    rw [hq_eq]
    have hrew : ((β : Matrix.GeneralLinearGroup (Fin n) F) * rootLiftTransv F i hi x * s)⁻¹ *
          ((β : Matrix.GeneralLinearGroup (Fin n) F) * (b * s * b')) =
        (s⁻¹ * ((rootLiftTransv F i hi x)⁻¹ * b) * s) * b' := by
      group
    rw [hrew]
    refine (iwahoriSubgroup F n).mul_mem ?_ hb'
    have hint_conj : s⁻¹ * ((rootLiftTransv F i hi x)⁻¹ * b) * s ∈ integralGLSubgroup F n :=
      (integralGLSubgroup F n).mul_mem
        ((integralGLSubgroup F n).mul_mem ((integralGLSubgroup F n).inv_mem hs_int)
          ((integralGLSubgroup F n).mul_mem
            ((integralGLSubgroup F n).inv_mem
              (iwahoriSubgroup_le_integralGLSubgroup F n (rootLiftTransv_mem_iwahori F i hi x)))
            (iwahoriSubgroup_le_integralGLSubgroup F n hb)))
        hs_int
    rw [mem_iwahoriSubgroup_iff_integral_and_valuation]
    refine ⟨hint_conj, fun a d hda ↦ ?_⟩
    set σ := Equiv.swap i j
    set t : 𝒪[F] := TauCeti.teichmullerLift F x
    have hmat_entry :
        (s⁻¹ * ((rootLiftTransv F i hi x)⁻¹ * b) * s).1 a d =
          if σ a = i then b.1 i (σ d) - (t : F) * b.1 j (σ d) else b.1 (σ a) (σ d) := by
      rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
      unfold rootLiftTransv
      rw [glTransv_def, TauCeti.transvectionUnit_inv, Units.val_mul,
        TauCeti.coe_transvectionUnit_eq_one_add_single, add_mul, one_mul, Matrix.add_apply,
        single_mul_matrix_apply F i j (σ a) (σ d) (-(t : F)) b.1]
      split_ifs with hσa
      · change b.1 (σ a) (σ d) + -(t : F) * b.1 j (σ d) = b.1 i (σ d) - (t : F) * b.1 j (σ d)
        rw [hσa]
        ring
      · change b.1 (σ a) (σ d) + 0 = b.1 (σ a) (σ d)
        ring
    rw [hmat_entry]
    by_cases hpair : a = j ∧ d = i
    · rcases hpair with ⟨ha, hd⟩
      rw [ha, hd]
      have hσj : σ j = i := Equiv.swap_apply_right i j
      have hσi : σ i = j := Equiv.swap_apply_left i j
      rw [hσj, hσi]
      simp only [↓reduceIte]
      have hb_ij : b.1 i j = ((b₀.1 i j : 𝒪[F]) : F) := by
        rw [← hb₀_eq]
        rfl
      have hb_jj : b.1 j j = ((b₀.1 j j : 𝒪[F]) : F) := by
        rw [← hb₀_eq]
        rfl
      rw [hb_ij, hb_jj]
      set rem : 𝒪[F] := b₀.1 i j - t * b₀.1 j j
      have hrem_coe : ((b₀.1 i j : 𝒪[F]) : F) - (t : F) * ((b₀.1 j j : 𝒪[F]) : F) = (rem : F) :=
        rfl
      rw [hrem_coe]
      apply (valuation F).mem_maximalIdeal_iff.mp
      rw [← IsLocalRing.residue_eq_zero_iff]
      change IsLocalRing.residue 𝒪[F] rem = 0
      simp only [rem, t, map_sub, map_mul, TauCeti.residue_teichmullerLift, x]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hres_ne).symm
    · have hlt_σ : σ d < σ a := swap_adj_order_of_ne i hi hda hpair
      by_cases hσa : σ a = i
      · simp only [hσa, ↓reduceIte]
        have hlt_i : σ d < i := hσa ▸ hlt_σ
        have hlt_j : σ d < j := hlt_i.trans (Nat.lt_succ_self i.val)
        have hv1 : valuation F (b.1 i (σ d)) < 1 := hb_low i (σ d) hlt_i
        have hv2 : valuation F ((t : F) * b.1 j (σ d)) < 1 := by
          rw [map_mul]
          have ht_le : valuation F (t : F) ≤ 1 :=
            (Valuation.mem_integer_iff (valuation F) _).mp t.2
          exact (mul_le_of_le_one_left' ht_le).trans_lt (hb_low j (σ d) hlt_j)
        exact ((valuation F).map_sub _ _).trans_lt (max_lt hv1 hv2)
      · simp only [hσa, ↓reduceIte]
        exact hb_low (σ a) (σ d) hlt_σ
  · rintro ⟨x, rfl⟩
    unfold simpleReflOrbitMap
    rw [HeckeCoset.mk_bot_mem_smulOrbit_iff]
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨rootLiftTransv F i hi x, rootLiftTransv_mem_iwahori F i hi x, 1,
       (iwahoriSubgroup F n).one_mem, ?_⟩
    group

/-- For every simple finite reflection `s_i` (`i + 1 < n`), the Iwahori double coset
`I_n(F) s_i I_n(F)` has degree `Nat.card 𝓀[F]`. -/
theorem heckeConvCoset_degree_simpleFiniteRefl (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (heckeConvCoset F ϖ (simpleFiniteRefl i hi)).degree = Nat.card 𝓀[F] := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  set D := heckeConvCoset F ϖ (simpleFiniteRefl i hi)
  set g : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ (simpleFiniteRefl i hi), Submonoid.mem_top _⟩
  have hcard1 : (HeckeCoset.smulOrbit (iwahoriSubgroup F n) D.rep 1).card = D.degree := by
    rw [HeckeCoset.smulOrbit_card, HeckeCoset.degree_eq_card_decompQuotient]
  have horb_eq : HeckeCoset.smulOrbit (iwahoriSubgroup F n) D.rep 1 =
      HeckeCoset.smulOrbit (iwahoriSubgroup F n) g 1 :=
    HeckeCoset.smulOrbit_congr_left 1 (HeckeCoset.mk_rep D)
  rw [← hcard1, horb_eq, smulOrbit_simpleFiniteRefl_eq F ϖ i hi 1]
  exact (Finset.card_image_of_injective _ (simpleReflOrbitMap_injective F ϖ i hi _)).trans
    (by rw [Finset.card_univ, Nat.card_eq_fintype_card])

/-- For every uniformizer `ϖ` and `2 ≤ n`, the lowest-alcove affine reflection double coset
`I_n(F) s_{\mathrm{aff}} I_n(F)` has degree `Nat.card 𝓀[F]`. -/
theorem heckeConvCoset_degree_affineRefl {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} (hn : 2 ≤ n) :
    (heckeConvCoset F ϖ (affineRefl n hn)).degree = Nat.card 𝓀[F] := by
  let _ : NeZero n := ⟨by omega⟩
  set dHom := LeftCosetModule.deg
    (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) (iwahoriSubgroup F n) ℤ
  have hd_eval : ∀ w : ExtendedAffineWeyl n,
      dHom (heckeConvT F ϖ ℤ w) = ((heckeConvCoset F ϖ w).degree : ℤ) := by
    intro w
    rw [heckeConvT_def]
    rw [LeftCosetModule.deg_single, nsmul_one]
  set Tω := heckeConvT F ϖ ℤ (omegaShift n)
  set Tω_inv := heckeConvT F ϖ ℤ (omegaShift n)⁻¹
  set Ts0 :=
    heckeConvT F ϖ ℤ (simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
  have hω_mul_inv : Tω * Tω_inv = 1 := by
    have h := heckeConvT_omegaShift_zpow_mul F hϖ ℤ 1 (omegaShift n)⁻¹
    simp only [zpow_one, mul_inv_cancel, heckeConvT_one] at h
    exact h.symm
  have hd_unit : dHom Tω * dHom Tω_inv = 1 := by
    rw [← map_mul, hω_mul_inv, map_one]
  have hd_eq : dHom (heckeConvT F ϖ ℤ (affineRefl n hn)) = dHom Ts0 := by
    rw [heckeConvT_affineRefl_eq_conj F hϖ ℤ hn, map_mul, map_mul]
    calc
      dHom Tω * dHom Ts0 * dHom Tω_inv
        = dHom Ts0 * (dHom Tω * dHom Tω_inv) := by ring
      _ = dHom Ts0 * 1 := by rw [hd_unit]
      _ = dHom Ts0 := mul_one _
  rw [hd_eval, hd_eval] at hd_eq
  exact (Int.ofNat.inj hd_eq).trans
    (heckeConvCoset_degree_simpleFiniteRefl F ϖ ⟨0, by omega⟩
      (Nat.lt_of_lt_of_le Nat.one_lt_two hn))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem permutationGL_swap_mul_self {n : ℕ} (i j : Fin n) :
    TauCeti.permutationGL (k := F) (Equiv.swap i j) *
      TauCeti.permutationGL (Equiv.swap i j) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

private theorem bruhat_two_by_two_step (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (β : Matrix.GeneralLinearGroup (Fin n) F) (x : 𝓀[F]) {y : 𝓀[F]} (hy : y ≠ 0) :
    HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
        ⟨β * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
          rootLiftTransv F i hi y * monomialGL ϖ (simpleFiniteRefl i hi),
          Submonoid.mem_top _⟩ =
      simpleReflOrbitMap F ϖ i hi β (x + y⁻¹) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s := TauCeti.permutationGL (k := F) (Equiv.swap i j)
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  have hs_sq : s * s = 1 := permutationGL_swap_mul_self F i j
  have hs_eq : monomialGL ϖ (simpleFiniteRefl i hi) = s :=
    monomialGL_simpleFiniteRefl_eq ϖ i hi
  set v : 𝒪[F] := TauCeti.teichmullerLift F y
  set vinv : 𝒪[F] := TauCeti.teichmullerLift F y⁻¹
  have hv_mul : (v : F) * (vinv : F) = 1 := by
    have h1 : v * vinv = 1 := by
      change TauCeti.teichmullerLift F y * TauCeti.teichmullerLift F y⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    simpa using congrArg (Subtype.val : 𝒪[F] → F) h1
  set B : Matrix.GeneralLinearGroup (Fin n) F :=
    TauCeti.transvectionUnit hij.symm (-(vinv : F)) * TauCeti.transvectionUnit hij (v : F) * s
  have hB_iw : B ∈ iwahoriSubgroup F n := by
    have hs_int : s ∈ integralGLSubgroup F n :=
      ⟨TauCeti.permutationGL (Equiv.swap i j),
        TauCeti.map_permutationGL (algebraMap 𝒪[F] F) (Equiv.swap i j)⟩
    have hv_int : TauCeti.transvectionUnit hij (v : F) ∈ integralGLSubgroup F n :=
      ⟨TauCeti.transvectionUnit hij v, TauCeti.map_transvectionUnit (algebraMap 𝒪[F] F) hij v⟩
    have hvinv_int : TauCeti.transvectionUnit hij.symm (-(vinv : F)) ∈ integralGLSubgroup F n :=
      ⟨TauCeti.transvectionUnit hij.symm (-vinv), by
        refine (TauCeti.map_transvectionUnit (algebraMap 𝒪[F] F) hij.symm (-vinv)).trans ?_
        rw [map_neg]
        rfl⟩
    rw [mem_iwahoriSubgroup_iff_integral_and_valuation]
    refine ⟨(integralGLSubgroup F n).mul_mem ((integralGLSubgroup F n).mul_mem hvinv_int hv_int)
      hs_int, fun a d hda ↦ ?_⟩
    have hzero : B.1 a d = 0 := by
      change ((TauCeti.transvectionUnit hij.symm (-(vinv : F)) *
        TauCeti.transvectionUnit hij (v : F)) * TauCeti.permutationGL (Equiv.swap i j)).1 a d = 0
      rw [TauCeti.coe_mul_permutationGL_apply, Units.val_mul,
        TauCeti.coe_transvectionUnit_eq_one_add_single,
        TauCeti.coe_transvectionUnit_eq_one_add_single]
      have hexp :
          ((1 + Matrix.single j i (-(vinv : F))) * (1 + Matrix.single i j (v : F))) =
            (1 : Matrix (Fin n) (Fin n) F) + Matrix.single j i (-(vinv : F)) +
              Matrix.single i j (v : F) + Matrix.single j j (-1 : F) := by
        rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul,
          Matrix.single_mul_single_same]
        have hneg : -(vinv : F) * (v : F) = -1 := by
          rw [neg_mul, mul_comm, hv_mul]
        rw [hneg]
        abel
      rw [hexp]
      set σ := Equiv.swap i j
      by_cases hpair : a = j ∧ d = i
      · rcases hpair with ⟨ha, hd⟩
        rw [ha, hd]
        have hσi : σ i = j := Equiv.swap_apply_left i j
        rw [hσi]
        simp [hij]
      · have hlt_σ : σ d < σ a := swap_adj_order_of_ne i hi hda hpair
        have ha_ne_σd : a ≠ σ d := by
          by_cases hdi : d = i
          · subst hdi
            have hσ : σ d = j := Equiv.swap_apply_left d j
            rw [hσ]
            exact fun h ↦ hpair ⟨h, rfl⟩
          · by_cases hdj : d = j
            · subst hdj
              have hσ : σ j = i := Equiv.swap_apply_right i j
              rw [hσ]
              have hdav : j.val < a.val := hda
              intro h
              subst h
              dsimp [j] at hdav
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hdi hdj]
              exact hda.ne'
        have hn1 : ¬ (j = a ∧ i = σ d) := by
          rintro ⟨rfl, hσ⟩
          have hd_eq : d = j := by
            have hc := congrArg σ hσ.symm
            simpa [σ] using hc
          exact hda.ne hd_eq
        have hn2 : ¬ (i = a ∧ j = σ d) := by
          rintro ⟨rfl, hσ⟩
          have hd_eq : d = i := by
            have hc := congrArg σ hσ.symm
            simpa [σ] using hc
          exact hda.ne hd_eq
        have hn3 : ¬ (j = a ∧ j = σ d) := by
          rintro ⟨rfl, hσ⟩
          exact ha_ne_σd hσ
        simp [ha_ne_σd, hn1, hn2, hn3]
    rw [hzero, map_zero]
    exact zero_lt_one
  have hs_fact : s * rootLiftTransv F i hi y * s =
      TauCeti.transvectionUnit hij (vinv : F) * s * B := by
    have hconj_inv : s * TauCeti.transvectionUnit hij (-(vinv : F)) * s =
        TauCeti.transvectionUnit hij.symm (-(vinv : F)) := by
      have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
      rw [← hs_inv]
      convert TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL
        (Equiv.swap i j) hij (-(vinv : F))
      · simp
      · simp
    have htransv_cancel :
        TauCeti.transvectionUnit hij (vinv : F) *
          TauCeti.transvectionUnit hij (-(vinv : F)) = 1 := by
      rw [← TauCeti.transvectionUnit_add, add_neg_cancel, TauCeti.transvectionUnit_zero]
    unfold rootLiftTransv
    rw [glTransv_def]
    calc
      s * TauCeti.transvectionUnit hij (v : F) * s
        = (TauCeti.transvectionUnit hij (vinv : F) *
            TauCeti.transvectionUnit hij (-(vinv : F))) *
            (s * TauCeti.transvectionUnit hij (v : F) * s) := by
            rw [htransv_cancel, one_mul]
      _ = TauCeti.transvectionUnit hij (vinv : F) * (s * s) *
            (TauCeti.transvectionUnit hij (-(vinv : F)) * s *
              TauCeti.transvectionUnit hij (v : F) * s) := by
            rw [hs_sq, mul_one]
            group
      _ = TauCeti.transvectionUnit hij (vinv : F) * s *
            ((s * TauCeti.transvectionUnit hij (-(vinv : F)) * s) *
              TauCeti.transvectionUnit hij (v : F) * s) := by
            group
      _ = TauCeti.transvectionUnit hij (vinv : F) * s * B := by
            rw [hconj_inv]
  set m : 𝒪[F] :=
    (TauCeti.teichmullerLift F x + vinv) - TauCeti.teichmullerLift F (x + y⁻¹)
  have hm_max : m ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [m, vinv, TauCeti.residue_teichmullerLift]
  have hm_iw : TauCeti.transvectionUnit hij.symm (m : F) ∈ iwahoriSubgroup F n :=
    maximalIdeal_transvection_mem_iwahoriSubgroup F hij.symm hm_max
  unfold simpleReflOrbitMap
  rw [HeckeCoset.mk_bot_eq_mk_bot, hs_eq]
  change (β * rootLiftTransv F i hi x * s * rootLiftTransv F i hi y * s)⁻¹ *
      (β * rootLiftTransv F i hi (x + y⁻¹) * s) ∈ iwahoriSubgroup F n
  have hstep1 : β * rootLiftTransv F i hi x * s * rootLiftTransv F i hi y * s =
      β * (rootLiftTransv F i hi x * TauCeti.transvectionUnit hij (vinv : F)) * s * B := by
    calc
      β * rootLiftTransv F i hi x * s * rootLiftTransv F i hi y * s
        = β * rootLiftTransv F i hi x * (s * rootLiftTransv F i hi y * s) := by group
      _ = β * rootLiftTransv F i hi x * (TauCeti.transvectionUnit hij (vinv : F) * s * B) := by
            rw [hs_fact]
      _ = β * (rootLiftTransv F i hi x * TauCeti.transvectionUnit hij (vinv : F)) * s * B := by
            group
  have hstep2 : rootLiftTransv F i hi x * TauCeti.transvectionUnit hij (vinv : F) =
      rootLiftTransv F i hi (x + y⁻¹) * TauCeti.transvectionUnit hij (m : F) := by
    unfold rootLiftTransv
    rw [glTransv_def, glTransv_def]
    rw [← TauCeti.transvectionUnit_add, ← TauCeti.transvectionUnit_add]
    congr 1
    dsimp only [m]
    push_cast
    ring
  have hconj_m : s⁻¹ * TauCeti.transvectionUnit hij (-m : F) * s =
      TauCeti.transvectionUnit hij.symm (-(m : F)) := by
    convert TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL
      (Equiv.swap i j) hij (-(m : F))
    · simp
    · simp
  rw [hstep1, hstep2]
  have hquot :
      (β * (rootLiftTransv F i hi (x + y⁻¹) * TauCeti.transvectionUnit hij (m : F)) * s * B)⁻¹ *
        (β * rootLiftTransv F i hi (x + y⁻¹) * s) =
      B⁻¹ * (s⁻¹ * (TauCeti.transvectionUnit hij (m : F))⁻¹ * s) := by
    group
  rw [hquot, TauCeti.transvectionUnit_inv, hconj_m, ← TauCeti.transvectionUnit_inv]
  exact (iwahoriSubgroup F n).mul_mem
    ((iwahoriSubgroup F n).inv_mem hB_iw)
    ((iwahoriSubgroup F n).inv_mem hm_iw)

/-- Multiplication formula `T_{s_i} * T_{s_i} = q • 1 + (q - 1) • T_{s_i}` in
`IwahoriConvHecke F n R` for every simple finite reflection `s_i` (`i + 1 < n`). -/
theorem heckeConvT_mul_self_simpleFiniteRefl (ϖ : Fˣ) (R : Type*) [CommRing R]
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    heckeConvT F ϖ R (simpleFiniteRefl i hi) * heckeConvT F ϖ R (simpleFiniteRefl i hi) =
      (Nat.card 𝓀[F] : R) • (1 : IwahoriConvHecke F n R) +
        ((Nat.card 𝓀[F] : R) - 1) • heckeConvT F ϖ R (simpleFiniteRefl i hi) := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  set Ts := heckeConvT F ϖ R (simpleFiniteRefl i hi)
  refine LeftCosetModule.eq_of_smul_eq_smul fun m ↦ ?_
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ hm₁ hm₂ => rw [smul_add, smul_add, hm₁, hm₂]
  | single q₀ c =>
    induction q₀ using HeckeCoset.induction with
    | h β =>
      have hop_single : ∀ γ : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)),
          MulOpposite.op Ts • Finsupp.single (HeckeCoset.mk ⊥ (iwahoriSubgroup F n) γ) c =
            ∑ x : 𝓀[F], Finsupp.single (simpleReflOrbitMap F ϖ i hi (γ : _) x) c := by
        intro γ
        dsimp only [Ts]
        rw [heckeConvT_def]
        rw [LeftCosetModule.single_smul_single, mul_one]
        have hcongr := (HeckeCoset.smulOrbit_congr_left
          (HeckeCoset.mk ⊥ (iwahoriSubgroup F n) γ).rep
          (HeckeCoset.mk_rep (heckeConvCoset F ϖ (simpleFiniteRefl i hi)))).trans
          (HeckeCoset.smulOrbit_congr
            ⟨monomialGL ϖ (simpleFiniteRefl i hi), Submonoid.mem_top _⟩
            (HeckeCoset.mk_rep (HeckeCoset.mk ⊥ (iwahoriSubgroup F n) γ)))
        rw [hcongr, smulOrbit_simpleFiniteRefl_eq F ϖ i hi γ,
          Finset.sum_image (fun _ _ _ _ h ↦ simpleReflOrbitMap_injective F ϖ i hi (γ : _) h)]
      rw [MulOpposite.op_mul, mul_smul, hop_single β, Finset.smul_sum]
      have hstep2 : ∀ x : 𝓀[F],
          MulOpposite.op Ts • Finsupp.single (simpleReflOrbitMap F ϖ i hi (β : _) x) c =
            ∑ y : 𝓀[F], Finsupp.single
              (HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
                ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
                  rootLiftTransv F i hi y * monomialGL ϖ (simpleFiniteRefl i hi),
                  Submonoid.mem_top _⟩) c := by
        intro x
        exact hop_single
          ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi),
            Submonoid.mem_top _⟩
      simp_rw [hstep2]
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : 𝓀[F]))]
      have hy0 : ∀ x : 𝓀[F],
          HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
            ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
              rootLiftTransv F i hi 0 * monomialGL ϖ (simpleFiniteRefl i hi),
              Submonoid.mem_top _⟩ =
            HeckeCoset.mk ⊥ (iwahoriSubgroup F n) β := by
        intro x
        have hu0 : rootLiftTransv F i hi 0 = 1 := by
          unfold rootLiftTransv
          rw [glTransv_def]
          simp
        have hss : monomialGL ϖ (simpleFiniteRefl i hi) * monomialGL ϖ (simpleFiniteRefl i hi) =
            1 := by
          rw [← map_mul, simpleFiniteRefl_mul_self, map_one]
        rw [hu0, mul_one, mul_assoc ((β : _) * rootLiftTransv F i hi x), hss, mul_one,
          HeckeCoset.mk_bot_eq_mk_bot]
        change ((β : _) * rootLiftTransv F i hi x)⁻¹ * (β : _) ∈ iwahoriSubgroup F n
        have hrew : ((β : _) * rootLiftTransv F i hi x)⁻¹ * (β : _) =
            (rootLiftTransv F i hi x)⁻¹ := by
          group
        rw [hrew]
        exact (iwahoriSubgroup F n).inv_mem (rootLiftTransv_mem_iwahori F i hi x)
      have hsum_zero :
          (∑ x : 𝓀[F], Finsupp.single
              (HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
                ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
                  rootLiftTransv F i hi 0 * monomialGL ϖ (simpleFiniteRefl i hi),
                  Submonoid.mem_top _⟩) c) =
            (Nat.card 𝓀[F] : R) •
              (MulOpposite.op (1 : IwahoriConvHecke F n R) •
                Finsupp.single (HeckeCoset.mk ⊥ (iwahoriSubgroup F n) β) c) := by
        simp_rw [hy0]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          MulOpposite.op_one, one_smul, Nat.cast_smul_eq_nsmul]
      have hsum_ne : ∀ y ∈ (Finset.univ : Finset 𝓀[F]).erase 0,
          (∑ x : 𝓀[F], Finsupp.single
              (HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
                ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
                  rootLiftTransv F i hi y * monomialGL ϖ (simpleFiniteRefl i hi),
                  Submonoid.mem_top _⟩) c) =
            MulOpposite.op Ts •
              Finsupp.single (HeckeCoset.mk ⊥ (iwahoriSubgroup F n) β) c := by
        intro y hy_mem
        have hy : y ≠ 0 := (Finset.mem_erase.mp hy_mem).1
        have hcongr_x : ∀ x : 𝓀[F],
            Finsupp.single
              (HeckeCoset.mk ⊥ (iwahoriSubgroup F n)
                ⟨(β : _) * rootLiftTransv F i hi x * monomialGL ϖ (simpleFiniteRefl i hi) *
                  rootLiftTransv F i hi y * monomialGL ϖ (simpleFiniteRefl i hi),
                  Submonoid.mem_top _⟩) c =
              Finsupp.single (simpleReflOrbitMap F ϖ i hi (β : _) (x + y⁻¹)) c :=
          fun x ↦ congrArg (fun z ↦ Finsupp.single z c)
            (bruhat_two_by_two_step F ϖ i hi (β : _) x hy)
        simp_rw [hcongr_x]
        rw [hop_single β]
        exact Equiv.sum_comp (Equiv.addRight y⁻¹)
          (fun z ↦ Finsupp.single (simpleReflOrbitMap F ϖ i hi (β : _) z) c)
      rw [hsum_zero, Finset.sum_congr rfl hsum_ne, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : 𝓀[F])), Finset.card_univ,
        ← Nat.card_eq_fintype_card]
      have hq_ge_one : 1 ≤ Nat.card 𝓀[F] := Nat.card_pos
      rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_sub hq_ge_one, Nat.cast_one]
      rw [MulOpposite.op_add, LeftCosetModule.add_smul, MulOpposite.op_smul,
        MulOpposite.op_smul, smul_assoc, smul_assoc]

/-- Concrete finite-reflection quadratic relation `(T_{s_i} + 1)(T_{s_i} - q) = 0` in
`IwahoriConvHecke F n R`, where `q = Nat.card 𝓀[F]`. -/
theorem heckeConvT_quadratic_finite (ϖ : Fˣ) (R : Type*) [CommRing R]
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (heckeConvT F ϖ R (simpleFiniteRefl i hi) + 1) *
      (heckeConvT F ϖ R (simpleFiniteRefl i hi) -
        algebraMap R (IwahoriConvHecke F n R) (Nat.card 𝓀[F])) = 0 := by
  set Ts := heckeConvT F ϖ R (simpleFiniteRefl i hi)
  set qR : R := (Nat.card 𝓀[F] : R)
  have halg : algebraMap R (IwahoriConvHecke F n R) (Nat.card 𝓀[F]) = qR • 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
  have hsq : Ts * Ts = qR • 1 + (qR - 1) • Ts :=
    heckeConvT_mul_self_simpleFiniteRefl F ϖ R i hi
  rw [halg]
  calc
    (Ts + 1) * (Ts - qR • 1)
      = Ts * Ts + Ts - Ts * (qR • 1) - qR • 1 := by
          rw [mul_sub, add_mul, one_mul, add_mul, one_mul]
          abel
    _ = (qR • 1 + (qR - 1) • Ts) + Ts - qR • Ts - qR • 1 := by
          rw [hsq, mul_smul_comm, mul_one]
    _ = 0 := by
          rw [sub_smul, one_smul]
          abel

/-- Concrete affine-reflection quadratic relation
`(T_{s_{\mathrm{aff}}} + 1)(T_{s_{\mathrm{aff}}} - q) = 0` in `IwahoriConvHecke F n R` for `2 ≤ n`
and uniformizer `ϖ`, where `q = Nat.card 𝓀[F]`. -/
theorem heckeConvT_quadratic_affine {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (heckeConvT F ϖ R (affineRefl n hn) + 1) *
      (heckeConvT F ϖ R (affineRefl n hn) -
        algebraMap R (IwahoriConvHecke F n R) (Nat.card 𝓀[F])) = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  set Tω := heckeConvT F ϖ R (omegaShift n)
  set Tω_inv := heckeConvT F ϖ R (omegaShift n)⁻¹
  set Ts0 :=
    heckeConvT F ϖ R (simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
  set c := algebraMap R (IwahoriConvHecke F n R) (Nat.card 𝓀[F])
  have hω_inv_mul : Tω_inv * Tω = 1 := by
    have h := heckeConvT_omegaShift_zpow_mul F hϖ R (-1) (omegaShift n)
    simp only [zpow_neg_one, inv_mul_cancel, heckeConvT_one] at h
    exact h.symm
  have hω_mul_inv : Tω * Tω_inv = 1 := by
    have h := heckeConvT_omegaShift_zpow_mul F hϖ R 1 (omegaShift n)⁻¹
    simp only [zpow_one, mul_inv_cancel, heckeConvT_one] at h
    exact h.symm
  have h1 : Tω * Ts0 * Tω_inv + 1 = Tω * (Ts0 + 1) * Tω_inv := by
    rw [mul_add, add_mul, mul_one, hω_mul_inv]
  have h2 : Tω * Ts0 * Tω_inv - c = Tω * (Ts0 - c) * Tω_inv := by
    have hc_comm : Tω * c = c * Tω := (Algebra.commutes (Nat.card 𝓀[F] : R) Tω).symm
    rw [mul_sub, sub_mul, hc_comm, mul_assoc c Tω Tω_inv, hω_mul_inv, mul_one]
  rw [heckeConvT_affineRefl_eq_conj F hϖ R hn, h1, h2]
  have hprod : (Tω * (Ts0 + 1) * Tω_inv) * (Tω * (Ts0 - c) * Tω_inv) =
      Tω * ((Ts0 + 1) * (Ts0 - c)) * Tω_inv := by
    calc
      (Tω * (Ts0 + 1) * Tω_inv) * (Tω * (Ts0 - c) * Tω_inv)
        = Tω * (Ts0 + 1) * ((Tω_inv * Tω) * ((Ts0 - c) * Tω_inv)) := by
            simp only [mul_assoc]
      _ = Tω * ((Ts0 + 1) * (Ts0 - c)) * Tω_inv := by
            rw [hω_inv_mul, one_mul]
            simp only [mul_assoc]
  rw [hprod,
    heckeConvT_quadratic_finite F ϖ R ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn),
    mul_zero, zero_mul]

end QuadraticRelations

/-! ### 3. Single-Step Length-Increasing Convolution -/

section SingleStepConvolution

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem s_mul_iwahori_factor_right (ϖ : Fˣ) {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {b : Matrix.GeneralLinearGroup (Fin n) F} (hb : b ∈ iwahoriSubgroup F n) :
    ∃ (b' : Matrix.GeneralLinearGroup (Fin n) F) (t : 𝒪[F]),
      b' ∈ iwahoriSubgroup F n ∧
        monomialGL ϖ (simpleFiniteRefl i hi) * b =
          b' * monomialGL ϖ (simpleFiniteRefl i hi) *
            glTransv F i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Nat.lt_succ_self i.val)) t := by
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := Fin.ne_of_lt (Nat.lt_succ_self i.val)
  set s := TauCeti.permutationGL (k := F) (Equiv.swap i j)
  have hs_eq : monomialGL ϖ (simpleFiniteRefl i hi) = s :=
    monomialGL_simpleFiniteRefl_eq ϖ i hi
  have hs_sq : s * s = 1 := by
    change TauCeti.permutationGL (Equiv.swap i j) * TauCeti.permutationGL (Equiv.swap i j) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
  have hs_int : s ∈ integralGLSubgroup F n :=
    ⟨TauCeti.permutationGL (Equiv.swap i j),
      TauCeti.map_permutationGL (algebraMap 𝒪[F] F) (Equiv.swap i j)⟩
  obtain ⟨b₀, hb₀_eq⟩ := iwahoriSubgroup_le_integralGLSubgroup F n hb
  have hb₀_iw : b₀ ∈ iwahoriIntSubgroup F n :=
    (integralGLHom_mem_iwahoriSubgroup_iff F b₀).mp (hb₀_eq ▸ hb)
  have hb_low := ((mem_iwahoriSubgroup_iff_integral_and_valuation F b).mp hb).2
  let b_res : TauCeti.upperTriangularGroup (Fin n) 𝓀[F] := ⟨residueGLHom F n b₀, hb₀_iw⟩
  have hdiag_unit : ((TauCeti.UpperTriangularGroup.diag b_res i : 𝓀[F]ˣ) : 𝓀[F]) =
      IsLocalRing.residue 𝒪[F] (b₀.1 i i) :=
    TauCeti.UpperTriangularGroup.diag_apply_val b_res i
  have hres_ne : IsLocalRing.residue 𝒪[F] (b₀.1 i i) ≠ 0 := by
    rw [← hdiag_unit]
    exact Units.ne_zero _
  set t : 𝒪[F] := TauCeti.teichmullerLift F
    (IsLocalRing.residue 𝒪[F] (b₀.1 i j) / IsLocalRing.residue 𝒪[F] (b₀.1 i i))
  set u := glTransv F i j hij t
  set b' := s * (b * u⁻¹) * s
  refine ⟨b', t, ?_, ?_⟩
  · have hu_int : u ∈ integralGLSubgroup F n :=
      iwahoriSubgroup_le_integralGLSubgroup F n
        (glTransv_mem_iwahoriSubgroup_of_lt F (Nat.lt_succ_self i.val) t)
    have hb'_int : b' ∈ integralGLSubgroup F n :=
      (integralGLSubgroup F n).mul_mem
        ((integralGLSubgroup F n).mul_mem hs_int
          ((integralGLSubgroup F n).mul_mem
            (iwahoriSubgroup_le_integralGLSubgroup F n hb)
            ((integralGLSubgroup F n).inv_mem hu_int)))
        hs_int
    rw [mem_iwahoriSubgroup_iff_integral_and_valuation]
    refine ⟨hb'_int, fun a d hda ↦ ?_⟩
    set σ := Equiv.swap i j
    have hb'_entry : b'.1 a d =
        if σ d = j then b.1 (σ a) j - b.1 (σ a) i * (t : F) else b.1 (σ a) (σ d) := by
      have hb'_rw : b' = s⁻¹ * (b * u⁻¹) * s := by rw [hs_inv]
      rw [hb'_rw, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
      unfold u
      rw [glTransv_def]
      rw [TauCeti.transvectionUnit_inv, Units.val_mul,
        TauCeti.coe_transvectionUnit_eq_one_add_single, mul_add, mul_one, Matrix.add_apply,
        matrix_mul_single_apply F i j (σ a) (σ d) (-(t : F)) b.1]
      split_ifs with hσd
      · change b.1 (σ a) (σ d) + b.1 (σ a) i * -(t : F) = b.1 (σ a) j - b.1 (σ a) i * (t : F)
        rw [hσd]
        ring
      · change b.1 (σ a) (σ d) + 0 = b.1 (σ a) (σ d)
        ring
    rw [hb'_entry]
    by_cases hpair : a = j ∧ d = i
    · rcases hpair with ⟨ha, hd⟩
      rw [ha, hd]
      have hσj : σ j = i := Equiv.swap_apply_right i j
      have hσi : σ i = j := Equiv.swap_apply_left i j
      rw [hσj, hσi]
      simp only [↓reduceIte]
      have hb_ij : b.1 i j = ((b₀.1 i j : 𝒪[F]) : F) := by
        rw [← hb₀_eq]
        rfl
      have hb_ii : b.1 i i = ((b₀.1 i i : 𝒪[F]) : F) := by
        rw [← hb₀_eq]
        rfl
      rw [hb_ij, hb_ii]
      set rem : 𝒪[F] := b₀.1 i j - b₀.1 i i * t
      have hrem_coe : ((b₀.1 i j : 𝒪[F]) : F) - ((b₀.1 i i : 𝒪[F]) : F) * (t : F) = (rem : F) :=
        rfl
      rw [hrem_coe]
      apply (valuation F).mem_maximalIdeal_iff.mp
      rw [← IsLocalRing.residue_eq_zero_iff]
      change IsLocalRing.residue 𝒪[F] rem = 0
      simp only [rem, t, map_sub, map_mul, TauCeti.residue_teichmullerLift]
      rw [mul_comm (IsLocalRing.residue 𝒪[F] (b₀.1 i i)), div_mul_cancel₀ _ hres_ne, sub_self]
    · have hlt_σ : σ d < σ a := swap_adj_order_of_ne i hi hda hpair
      by_cases hσd : σ d = j
      · simp only [hσd, ↓reduceIte]
        have hlt_j : j < σ a := hσd ▸ hlt_σ
        have hlt_i : i < σ a := (show i < j from Nat.lt_succ_self i.val).trans hlt_j
        have hv1 : valuation F (b.1 (σ a) j) < 1 := hb_low (σ a) j hlt_j
        have hv2 : valuation F (b.1 (σ a) i * (t : F)) < 1 := by
          rw [map_mul]
          have ht_le : valuation F (t : F) ≤ 1 :=
            (Valuation.mem_integer_iff (valuation F) _).mp t.2
          exact (mul_le_of_le_one_right' ht_le).trans_lt (hb_low (σ a) i hlt_i)
        exact ((valuation F).map_sub _ _).trans_lt (max_lt hv1 hv2)
      · simp only [hσd, ↓reduceIte]
        exact hb_low (σ a) (σ d) hlt_σ
  · rw [hs_eq]
    change s * b = (s * (b * u⁻¹) * s) * s * u
    calc
      s * b = s * (b * u⁻¹) * (s * s) * u := by
        rw [hs_sq, mul_one]
        group
      _ = (s * (b * u⁻¹) * s) * s * u := by group

/-- **Single-step finite-reflection convolution**: if conjugation by `(monomialGL ϖ w)⁻¹` carries
the simple root subgroup `U_{α_i}(𝒪_F)` into `iwahoriSubgroup F n` and the double-coset degree of
`s_i * w` multiplies that of `w` by `Nat.card 𝓀[F]`, then `T_{s_i} * T_w = T_{s_i w}` in
`IwahoriConvHecke F n R`. -/
theorem heckeConvT_simpleFiniteRefl_mul_of_conj_mem (ϖ : Fˣ) (R : Type*) [CommRing R]
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (w : ExtendedAffineWeyl n)
    (hconj : ∀ c : 𝒪[F],
      (monomialGL ϖ w)⁻¹ *
        glTransv F i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Nat.lt_succ_self i.val)) c *
        monomialGL ϖ w ∈ iwahoriSubgroup F n)
    (hdeg : (heckeConvCoset F ϖ (simpleFiniteRefl i hi * w)).degree =
      Nat.card 𝓀[F] * (heckeConvCoset F ϖ w).degree) :
    heckeConvT F ϖ R (simpleFiniteRefl i hi) * heckeConvT F ϖ R w =
      heckeConvT F ϖ R (simpleFiniteRefl i hi * w) := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  set I := iwahoriSubgroup F n
  set s := monomialGL ϖ (simpleFiniteRefl i hi)
  set w₀ := monomialGL ϖ w
  set g_w : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) := ⟨w₀, Submonoid.mem_top w₀⟩
  let _ : Fintype (DecompQuotient I I (g_w : _)) :=
    (fun g : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) ↦
      (inferInstance : Fintype (DecompQuotient I I (g : _)))) g_w
  set g_sw : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ (simpleFiniteRefl i hi * w), Submonoid.mem_top _⟩
  have hg_sw_val : (g_sw : Matrix.GeneralLinearGroup (Fin n) F) = s * w₀ :=
    map_mul (monomialGL ϖ) (simpleFiniteRefl i hi) w
  refine LeftCosetModule.eq_of_smul_eq_smul fun m ↦ ?_
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ hm₁ hm₂ => rw [smul_add, smul_add, hm₁, hm₂]
  | single q₀ c =>
    induction q₀ using HeckeCoset.induction with
    | h β =>
      have hop_s :
          MulOpposite.op (heckeConvT F ϖ R (simpleFiniteRefl i hi)) •
              Finsupp.single (HeckeCoset.mk ⊥ I β) c =
            ∑ x : 𝓀[F], Finsupp.single (simpleReflOrbitMap F ϖ i hi (β : _) x) c := by
        rw [heckeConvT_def]
        rw [LeftCosetModule.single_smul_single, mul_one]
        have hcongr := (HeckeCoset.smulOrbit_congr_left
          (HeckeCoset.mk ⊥ I β).rep
          (HeckeCoset.mk_rep (heckeConvCoset F ϖ (simpleFiniteRefl i hi)))).trans
          (HeckeCoset.smulOrbit_congr
            ⟨s, Submonoid.mem_top s⟩
            (HeckeCoset.mk_rep (HeckeCoset.mk ⊥ I β)))
        rw [hcongr, smulOrbit_simpleFiniteRefl_eq F ϖ i hi β,
          Finset.sum_image (fun _ _ _ _ h ↦ simpleReflOrbitMap_injective F ϖ i hi (β : _) h)]
      have hop_w : ∀ γ : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)),
          MulOpposite.op (heckeConvT F ϖ R w) • Finsupp.single (HeckeCoset.mk ⊥ I γ) c =
            ∑ v : DecompQuotient I I (g_w : _),
              Finsupp.single
                (HeckeCoset.mk ⊥ I ⟨(γ : _) * (v.out : _) * w₀, Submonoid.mem_top _⟩) c := by
        intro γ
        rw [heckeConvT_def]
        rw [LeftCosetModule.single_smul_single, mul_one]
        have hcongr := (HeckeCoset.smulOrbit_congr_left
          (HeckeCoset.mk ⊥ I γ).rep (HeckeCoset.mk_rep (heckeConvCoset F ϖ w))).trans
          (HeckeCoset.smulOrbit_congr g_w (HeckeCoset.mk_rep (HeckeCoset.mk ⊥ I γ)))
        rw [hcongr]
        set ψ : DecompQuotient I I (g_w : _) → HeckeCoset (⊤ : Submonoid _) ⊥ I := fun v ↦
          HeckeCoset.mk ⊥ I ⟨(γ : _) * (v.out : _) * w₀, Submonoid.mem_top _⟩
        have himg : HeckeCoset.smulOrbit I g_w γ = Finset.univ.image ψ :=
          HeckeCoset.smulOrbit_eq_image g_w γ
        have hcard_eq : (Finset.univ.image ψ).card =
            (Finset.univ : Finset (DecompQuotient I I (g_w : _))).card := by
          rw [← himg, HeckeCoset.smulOrbit_card, Finset.card_univ]
        rw [himg, Finset.sum_image (Finset.card_image_iff.mp hcard_eq)]
      rw [MulOpposite.op_mul, mul_smul, hop_s, Finset.smul_sum]
      set Φ : 𝓀[F] × DecompQuotient I I (g_w : _) → HeckeCoset (⊤ : Submonoid _) ⊥ I := fun p ↦
        HeckeCoset.mk ⊥ I
          ⟨(β : _) * rootLiftTransv F i hi p.1 * s * (p.2.out : _) * w₀, Submonoid.mem_top _⟩
      have hstep_w : ∀ x : 𝓀[F],
          MulOpposite.op (heckeConvT F ϖ R w) •
              Finsupp.single (simpleReflOrbitMap F ϖ i hi (β : _) x) c =
            ∑ v : DecompQuotient I I (g_w : _), Finsupp.single (Φ (x, v)) c := by
        intro x
        exact hop_w ⟨(β : _) * rootLiftTransv F i hi x * s, Submonoid.mem_top _⟩
      simp_rw [hstep_w]
      rw [← Fintype.sum_prod_type']
      have himg_sw : Finset.univ.image Φ = HeckeCoset.smulOrbit I g_sw β := by
        ext q
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, v⟩, rfl⟩
          unfold Φ
          rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, hg_sw_val]
          obtain ⟨b', t, hb', hsb⟩ :=
            s_mul_iwahori_factor_right F ϖ i hi (v.out : I).2
          set u_t := glTransv F i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Nat.lt_succ_self i.val)) t
          refine DoubleCoset.mem_doubleCoset.mpr
            ⟨rootLiftTransv F i hi x * b',
             I.mul_mem (rootLiftTransv_mem_iwahori F i hi x) hb',
             w₀⁻¹ * u_t * w₀, hconj t, ?_⟩
          change (β : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ *
              ((β : _) * rootLiftTransv F i hi x * s * (v.out : _) * w₀) =
            (rootLiftTransv F i hi x * b') * (s * w₀) * (w₀⁻¹ * u_t * w₀)
          calc
            (β : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ *
                ((β : _) * rootLiftTransv F i hi x * s * (v.out : _) * w₀)
              = rootLiftTransv F i hi x * (s * (v.out : _)) * w₀ := by group
            _ = rootLiftTransv F i hi x * (b' * s * u_t) * w₀ := by rw [hsb]
            _ = (rootLiftTransv F i hi x * b') * (s * w₀) * (w₀⁻¹ * u_t * w₀) := by group
        · intro hq
          have hmemDC : (β : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ *
              (q.rep : Matrix.GeneralLinearGroup (Fin n) F) ∈
              DoubleCoset.doubleCoset (s * w₀) (I : Set _) I := by
            have hq' : HeckeCoset.mk ⊥ I q.rep ∈ HeckeCoset.smulOrbit I g_sw β := by
              rwa [HeckeCoset.mk_rep]
            rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, hg_sw_val] at hq'
            exact hq'
          obtain ⟨b₁, hb₁, b₂, hb₂, hprod⟩ := DoubleCoset.mem_doubleCoset.mp hmemDC
          have hbs_mem : HeckeCoset.mk ⊥ I ⟨b₁ * s, Submonoid.mem_top _⟩ ∈
              HeckeCoset.smulOrbit I ⟨s, Submonoid.mem_top s⟩ 1 := by
            rw [HeckeCoset.mk_bot_mem_smulOrbit_iff]
            refine DoubleCoset.mem_doubleCoset.mpr ⟨b₁, hb₁, 1, I.one_mem, ?_⟩
            change (1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ * (b₁ * s) = b₁ * s * 1
            group
          rw [smulOrbit_simpleFiniteRefl_eq F ϖ i hi 1, Finset.mem_image] at hbs_mem
          obtain ⟨x, _, hx⟩ := hbs_mem
          unfold simpleReflOrbitMap at hx
          have hb₃ : (1 * rootLiftTransv F i hi x * s)⁻¹ * (b₁ * s) ∈ I :=
            HeckeCoset.mk_bot_eq_mk_bot.mp hx
          set b₃ := (rootLiftTransv F i hi x * s)⁻¹ * (b₁ * s)
          have hb₃_mem : b₃ ∈ I := by simpa [b₃, one_mul] using hb₃
          have hq_in_w : ((β : _) * rootLiftTransv F i hi x * s)⁻¹ * (q.rep : _) ∈
              DoubleCoset.doubleCoset w₀ (I : Set _) I := by
            refine DoubleCoset.mem_doubleCoset.mpr ⟨b₃, hb₃_mem, b₂, hb₂, ?_⟩
            have hq_eq : (q.rep : Matrix.GeneralLinearGroup (Fin n) F) =
                (β : _) * (b₁ * (s * w₀) * b₂) := by
              rw [← hprod]
              group
            rw [hq_eq]
            dsimp [b₃]
            group
          have horb_w : HeckeCoset.mk ⊥ I q.rep ∈
              HeckeCoset.smulOrbit I g_w
                ⟨(β : _) * rootLiftTransv F i hi x * s, Submonoid.mem_top _⟩ :=
            HeckeCoset.mk_bot_mem_smulOrbit_iff.mpr hq_in_w
          obtain ⟨v, hv⟩ := HeckeCoset.mem_smulOrbit.mp horb_w
          refine ⟨(x, v), ?_⟩
          exact hv.trans (HeckeCoset.mk_rep q)
      have hcard_sw : (HeckeCoset.smulOrbit I g_sw β).card =
          (heckeConvCoset F ϖ (simpleFiniteRefl i hi * w)).degree := by
        have hcongr := HeckeCoset.smulOrbit_congr_left β
          (HeckeCoset.mk_rep (heckeConvCoset F ϖ (simpleFiniteRefl i hi * w)))
        rw [← hcongr, HeckeCoset.smulOrbit_card, HeckeCoset.degree_eq_card_decompQuotient]
      have hcard_w : Fintype.card (DecompQuotient I I (g_w : _)) =
          (heckeConvCoset F ϖ w).degree := by
        have h1 : (HeckeCoset.smulOrbit I g_w 1).card =
            Fintype.card (DecompQuotient I I (g_w : _)) := HeckeCoset.smulOrbit_card g_w 1
        have hcongr := HeckeCoset.smulOrbit_congr_left 1
          (HeckeCoset.mk_rep (heckeConvCoset F ϖ w))
        rw [← h1, ← hcongr, HeckeCoset.smulOrbit_card, HeckeCoset.degree_eq_card_decompQuotient]
      have hcard_Φ : (Finset.univ.image Φ).card =
          (Finset.univ : Finset (𝓀[F] × DecompQuotient I I (g_w : _))).card := by
        rw [himg_sw, hcard_sw, hdeg, Finset.card_univ, Fintype.card_prod,
          ← Nat.card_eq_fintype_card, hcard_w]
      rw [heckeConvT_def]
      rw [LeftCosetModule.single_smul_single, mul_one]
      have hcongr_rhs := (HeckeCoset.smulOrbit_congr_left
        (HeckeCoset.mk ⊥ I β).rep
        (HeckeCoset.mk_rep (heckeConvCoset F ϖ (simpleFiniteRefl i hi * w)))).trans
        (HeckeCoset.smulOrbit_congr g_sw (HeckeCoset.mk_rep (HeckeCoset.mk ⊥ I β)))
      rw [hcongr_rhs, ← himg_sw, Finset.sum_image (Finset.card_image_iff.mp hcard_Φ)]

/-- **Single-step affine-reflection convolution**: for `2 ≤ n` and uniformizer `ϖ`, if conjugation
by `(monomialGL ϖ w)⁻¹` sends `glAffineRootTransv F ϖ hn c` into `iwahoriSubgroup F n` for every
`c ∈ 𝒪[F]` and `(heckeConvCoset F ϖ (affineRefl n hn * w)).degree = Nat.card 𝓀[F] *
(heckeConvCoset F ϖ w).degree`, then `T_{s_{\mathrm{aff}}} * T_w = T_{s_{\mathrm{aff}} w}`. -/
theorem heckeConvT_affineRefl_mul_of_conj_mem {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : ExtendedAffineWeyl n)
    (hconj : ∀ c : 𝒪[F],
      (monomialGL ϖ w)⁻¹ * glAffineRootTransv F ϖ hn c * monomialGL ϖ w ∈
        iwahoriSubgroup F n)
    (hdeg : (heckeConvCoset F ϖ (affineRefl n hn * w)).degree =
      Nat.card 𝓀[F] * (heckeConvCoset F ϖ w).degree) :
    heckeConvT F ϖ R (affineRefl n hn) * heckeConvT F ϖ R w =
      heckeConvT F ϖ R (affineRefl n hn * w) := by
  let _ : NeZero n := ⟨by omega⟩
  set ω := omegaShift n
  set s0 := simpleFiniteRefl (⟨0, by omega⟩ : Fin n) (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
  set w' := ω⁻¹ * w
  have hconj' : ∀ c : 𝒪[F],
      (monomialGL ϖ w')⁻¹ *
        glTransv F ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_lt Nat.zero_lt_one) c *
        monomialGL ϖ w' ∈ iwahoriSubgroup F n := by
    intro c
    have hm : monomialGL ϖ w' = (monomialGL ϖ ω)⁻¹ * monomialGL ϖ w := by
      dsimp [w']
      rw [map_mul, map_inv]
    have hrew : (monomialGL ϖ w')⁻¹ *
          glTransv F ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_lt Nat.zero_lt_one) c *
          monomialGL ϖ w' =
        (monomialGL ϖ w)⁻¹ *
          (monomialGL ϖ ω *
            glTransv F ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_lt Nat.zero_lt_one) c *
            (monomialGL ϖ ω)⁻¹) *
          monomialGL ϖ w := by
      rw [hm]
      group
    rw [hrew, heckeConv_omegaShift_conj_glTransv_zero F ϖ hn c]
    exact hconj c
  have hsw_eq : affineRefl n hn * w = ω * (s0 * w') := by
    rw [heckeConv_affineRefl_eq_omegaShift_conj n hn]
    dsimp [s0, ω, w']
    group
  have hdeg' : (heckeConvCoset F ϖ (s0 * w')).degree =
      Nat.card 𝓀[F] * (heckeConvCoset F ϖ w').degree := by
    set dHom := LeftCosetModule.deg
      (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) (iwahoriSubgroup F n) ℤ
    have hd_eval : ∀ u : ExtendedAffineWeyl n,
        dHom (heckeConvT F ϖ ℤ u) = ((heckeConvCoset F ϖ u).degree : ℤ) := by
      intro u
      rw [heckeConvT_def]
      rw [LeftCosetModule.deg_single, nsmul_one]
    have h1 : heckeConvT F ϖ ℤ (s0 * w') =
        heckeConvT F ϖ ℤ ω⁻¹ * heckeConvT F ϖ ℤ (affineRefl n hn * w) := by
      have hz := heckeConvT_omegaShift_zpow_mul F hϖ ℤ (-1) (ω * (s0 * w'))
      simp only [zpow_neg_one] at hz
      have hcancel : ω⁻¹ * (ω * (s0 * w')) = s0 * w' := inv_mul_cancel_left ω (s0 * w')
      rw [hcancel, ← hsw_eq] at hz
      exact hz
    have h2 : heckeConvT F ϖ ℤ w' = heckeConvT F ϖ ℤ ω⁻¹ * heckeConvT F ϖ ℤ w := by
      have hz := heckeConvT_omegaShift_zpow_mul F hϖ ℤ (-1) w
      simpa only [zpow_neg_one] using hz
    have hd_z : ((heckeConvCoset F ϖ (s0 * w')).degree : ℤ) =
        ((Nat.card 𝓀[F] * (heckeConvCoset F ϖ w').degree : ℕ) : ℤ) := by
      rw [← hd_eval (s0 * w'), h1, map_mul, hd_eval (affineRefl n hn * w), hdeg, Nat.cast_mul,
        ← hd_eval w, Nat.cast_mul, ← hd_eval w', h2, map_mul]
      ring
    exact Int.ofNat.inj hd_z
  have hstep := heckeConvT_simpleFiniteRefl_mul_of_conj_mem F ϖ R ⟨0, by omega⟩
    (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
    w' hconj' hdeg'
  have hw'_T : heckeConvT F ϖ R ω⁻¹ * heckeConvT F ϖ R w = heckeConvT F ϖ R w' := by
    have hz := heckeConvT_omegaShift_zpow_mul F hϖ R (-1) w
    simpa only [zpow_neg_one] using hz.symm
  have hω_sw : heckeConvT F ϖ R ω * heckeConvT F ϖ R (s0 * w') =
      heckeConvT F ϖ R (affineRefl n hn * w) := by
    have hz := heckeConvT_omegaShift_zpow_mul F hϖ R 1 (s0 * w')
    simp only [zpow_one] at hz
    change heckeConvT F ϖ R (ω * (s0 * w')) =
      heckeConvT F ϖ R ω * heckeConvT F ϖ R (s0 * w') at hz
    rw [← hsw_eq] at hz
    exact hz.symm
  rw [heckeConvT_affineRefl_eq_conj F hϖ R hn]
  calc
    (heckeConvT F ϖ R ω * heckeConvT F ϖ R s0 * heckeConvT F ϖ R ω⁻¹) * heckeConvT F ϖ R w
      = heckeConvT F ϖ R ω *
          (heckeConvT F ϖ R s0 * (heckeConvT F ϖ R ω⁻¹ * heckeConvT F ϖ R w)) := by
          simp only [mul_assoc]
    _ = heckeConvT F ϖ R ω * (heckeConvT F ϖ R s0 * heckeConvT F ϖ R w') := by rw [hw'_T]
    _ = heckeConvT F ϖ R ω * heckeConvT F ϖ R (s0 * w') := by rw [hstep]
    _ = heckeConvT F ϖ R (affineRefl n hn * w) := hω_sw

/-- Unconditional specialization of `heckeConvT_simpleFiniteRefl_mul_of_conj_mem` at `w = 1`. -/
theorem heckeConvT_simpleFiniteRefl_mul_one (ϖ : Fˣ) (R : Type*) [CommRing R]
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    heckeConvT F ϖ R (simpleFiniteRefl i hi) * heckeConvT F ϖ R 1 =
      heckeConvT F ϖ R (simpleFiniteRefl i hi * 1) := by
  refine heckeConvT_simpleFiniteRefl_mul_of_conj_mem F ϖ R i hi 1 (fun c ↦ ?_) ?_
  · rw [map_one, inv_one, one_mul, mul_one]
    exact glTransv_mem_iwahoriSubgroup_of_lt F (Nat.lt_succ_self i.val) c
  · rw [mul_one, heckeConvCoset_one, HeckeCoset.degree_one, mul_one]
    exact heckeConvCoset_degree_simpleFiniteRefl F ϖ i hi

/-- Unconditional specialization of `heckeConvT_affineRefl_mul_of_conj_mem` at `w = 1`. -/
theorem heckeConvT_affineRefl_mul_one {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    heckeConvT F ϖ R (affineRefl n hn) * heckeConvT F ϖ R 1 =
      heckeConvT F ϖ R (affineRefl n hn * 1) := by
  refine heckeConvT_affineRefl_mul_of_conj_mem F hϖ R hn 1 (fun c ↦ ?_) ?_
  · rw [map_one, inv_one, one_mul, mul_one]
    exact glAffineRootTransv_mem_iwahoriSubgroup F hϖ hn c
  · rw [mul_one, heckeConvCoset_one, HeckeCoset.degree_one, mul_one]
    exact heckeConvCoset_degree_affineRefl F hϖ hn

end SingleStepConvolution

section ConcretePadicConvWitnesses

local instance instFactPrimeTwoConv : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeConv : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete `ℚ_[2]` quadratic and degree identities at residue cardinality `q = 2` in
`GL_2(ℚ_[2])`. -/
theorem heckeConvT_padicTwo_glTwo_relations :
    let ϖ₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    (heckeConvCoset ℚ_[2] ϖ₂
        (simpleFiniteRefl (⟨0, Nat.zero_lt_two⟩ : Fin 2) Nat.one_lt_two)).degree = 2 ∧
      (heckeConvT ℚ_[2] ϖ₂ ℤ (simpleFiniteRefl (⟨0, Nat.zero_lt_two⟩ : Fin 2) Nat.one_lt_two) + 1) *
        (heckeConvT ℚ_[2] ϖ₂ ℤ
          (simpleFiniteRefl (⟨0, Nat.zero_lt_two⟩ : Fin 2) Nat.one_lt_two) - 2) = 0 ∧
      (heckeConvT ℚ_[2] ϖ₂ ℤ (affineRefl 2 (le_refl 2)) + 1) *
        (heckeConvT ℚ_[2] ϖ₂ ℤ (affineRefl 2 (le_refl 2)) - 2) = 0 := by
  set ϖ₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hϖ₂ : TauCeti.IsUniformizer ℚ_[2] ϖ₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  have hcard₂ : Nat.card 𝓀[ℚ_[2]] = 2 := Padic.natCard_residueField 2
  refine ⟨?_, ?_, ?_⟩
  · rw [heckeConvCoset_degree_simpleFiniteRefl, hcard₂]
  · have hq := heckeConvT_quadratic_finite ℚ_[2] ϖ₂ ℤ (⟨0, Nat.zero_lt_two⟩ : Fin 2) Nat.one_lt_two
    rwa [hcard₂, Nat.cast_ofNat, map_ofNat] at hq
  · have hq := heckeConvT_quadratic_affine ℚ_[2] hϖ₂ ℤ (le_refl 2)
    rwa [hcard₂, Nat.cast_ofNat, map_ofNat] at hq

/-- Concrete `ℚ_[3]` affine degree, normalizer shift, and quadratic identities at `q = 3` in
`GL_3(ℚ_[3])`. -/
theorem heckeConvT_padicThree_glThree_relations :
    let ϖ₃ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    (heckeConvCoset ℚ_[3] ϖ₃ (affineRefl 3 (by omega))).degree = 3 ∧
      heckeConvT ℚ_[3] ϖ₃ ℤ (omegaShift 3 ^ 2 * affineRefl 3 (by omega)) =
        heckeConvT ℚ_[3] ϖ₃ ℤ (omegaShift 3 ^ 2) * heckeConvT ℚ_[3] ϖ₃ ℤ (affineRefl 3 (by omega)) ∧
      (heckeConvT ℚ_[3] ϖ₃ ℤ (affineRefl 3 (by omega)) + 1) *
        (heckeConvT ℚ_[3] ϖ₃ ℤ (affineRefl 3 (by omega)) - 3) = 0 := by
  set ϖ₃ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hϖ₃ : TauCeti.IsUniformizer ℚ_[3] ϖ₃ := TauCeti.Padic.isUniformizer_natCast_self 3
  have hcard₃ : Nat.card 𝓀[ℚ_[3]] = 3 := Padic.natCard_residueField 3
  refine ⟨?_, heckeConvT_omegaShift_mul ℚ_[3] hϖ₃ ℤ 2 _, ?_⟩
  · rw [heckeConvCoset_degree_affineRefl ℚ_[3] hϖ₃, hcard₃]
  · have hq := heckeConvT_quadratic_affine ℚ_[3] hϖ₃ ℤ (by omega : 2 ≤ 3)
    rwa [hcard₃, Nat.cast_ofNat, map_ofNat] at hq

end ConcretePadicConvWitnesses

end PadicGroups
