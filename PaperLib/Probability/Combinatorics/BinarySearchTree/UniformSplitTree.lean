module

public import PaperLib.Probability.Combinatorics.BinarySearchTree.DevroyeConstant
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Infinite Uniform Split Tree Coupling for Binary Search Trees

Constructs the infinite uniform split space `[0, 1]^{List Bool}` equipped with countable product
Lebesgue measure `ProbabilityTheory.uniformSplitSpaceMeasure`, recursive split-tree occupancy
counts `ProbabilityTheory.uniformSplitCount`, and multiplicative path weights
`ProbabilityTheory.uniformPathWeight`. Establishes block-subtree independence, the exact level
emptiness coupling with uniform permutation binary search trees `bstOfPerm`, the deterministic
comparison `m * W(u, w) - |w| ≤ S_m(u, w)`, and the Gamma/Poisson lower tail bound
`e^{-a} a^{|w|} / |w|! ≤ ℙ(W(u, w) ≥ e^{-a})`.

## Main declarations

- `ProbabilityTheory.uniformSplitUnitMeasure`, `ProbabilityTheory.uniformSplitSpaceMeasure`.
- `ProbabilityTheory.uniformSplitCount`, `ProbabilityTheory.uniformPathWeight`.
- `ProbabilityTheory.map_blockSplit_uniformSplitSpaceMeasure`.
- `ProbabilityTheory.uniformMeasure_subtreeCount_bstOfPerm_eq_zero_eq_uniformSplitSpace`.
- `ProbabilityTheory.uniformSplitCount_ge_sub_length`.
- `ProbabilityTheory.uniformSplitSpaceMeasure_uniformPathWeight_ge`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section UniformSplitTree

/-- Lebesgue measure restricted to `[0, 1]` as the coordinate split law. -/
noncomputable abbrev uniformSplitUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `uniformSplitUnitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformSplitUnitMeasure :
    IsProbabilityMeasure uniformSplitUnitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Countable product measure `[0, 1]^{List Bool}` of independent uniform split coordinates. -/
noncomputable abbrev uniformSplitSpaceMeasure : Measure (List Bool → ℝ) :=
  Measure.infinitePi fun _ : List Bool ↦ uniformSplitUnitMeasure

/-- `uniformSplitSpaceMeasure` is a probability measure on `List Bool → ℝ`. -/
instance instIsProbabilityMeasureUniformSplitSpaceMeasure :
    IsProbabilityMeasure uniformSplitSpaceMeasure := by
  dsimp [uniformSplitSpaceMeasure]
  infer_instance

/-- Left child split size `min(m - 1, ⌊m * x⌋₊)` from `m` items and uniform coordinate `x`. -/
noncomputable def uniformSplitLeft (m : ℕ) (x : ℝ) : ℕ :=
  min (m - 1) ⌊(m : ℝ) * x⌋₊

/-- Right child split size `(m - 1) - uniformSplitLeft m x`. -/
noncomputable def uniformSplitRight (m : ℕ) (x : ℝ) : ℕ :=
  (m - 1) - uniformSplitLeft m x

/-- Recursive split-tree occupancy count `S_m(u, w)` along binary word `w`. -/
noncomputable def uniformSplitCount : ℕ → (List Bool → ℝ) → List Bool → ℕ
  | m, _, [] => m
  | 0, _, _ :: _ => 0
  | m + 1, u, false :: w =>
    uniformSplitCount (uniformSplitLeft (m + 1) (u [])) (fun y ↦ u (false :: y)) w
  | m + 1, u, true :: w =>
    uniformSplitCount (uniformSplitRight (m + 1) (u [])) (fun y ↦ u (true :: y)) w

/-- Multiplicative path weight `W(u, w)` along binary word `w`. -/
noncomputable def uniformPathWeight : (List Bool → ℝ) → List Bool → ℝ
  | _, [] => 1
  | u, false :: w => u [] * uniformPathWeight (fun y ↦ u (false :: y)) w
  | u, true :: w => (1 - u []) * uniformPathWeight (fun y ↦ u (true :: y)) w

/-- Measurability of `u ↦ uniformSplitCount m u w`. -/
theorem measurable_uniformSplitCount : ∀ (w : List Bool) (m : ℕ),
    Measurable fun u : List Bool → ℝ ↦ uniformSplitCount m u w
  | [], m => measurable_const
  | b :: w, 0 => measurable_const
  | false :: w, m + 1 => by
    have hL : Measurable fun u : List Bool → ℝ ↦ uniformSplitLeft (m + 1) (u []) := by
      dsimp [uniformSplitLeft]
      exact measurable_const.min ((measurable_const.mul (measurable_pi_apply [])).nat_floor)
    have hpre : ∀ S : Set ℕ,
        (fun u : List Bool → ℝ ↦ uniformSplitCount (m + 1) u (false :: w)) ⁻¹' S =
          ⋃ r : ℕ, {u | uniformSplitLeft (m + 1) (u []) = r} ∩
            ((fun (u : List Bool → ℝ) (y : List Bool) ↦ u (false :: y)) ⁻¹'
              ((fun v ↦ uniformSplitCount r v w) ⁻¹' S)) := by
      intro S; ext u; simp [uniformSplitCount]
    refine fun S _ ↦ (hpre S) ▸ MeasurableSet.iUnion fun r ↦
      (hL (MeasurableSet.singleton r)).inter ?_
    exact (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (false :: y))
      (measurable_uniformSplitCount w r .of_discrete)
  | true :: w, m + 1 => by
    have hR : Measurable fun u : List Bool → ℝ ↦ uniformSplitRight (m + 1) (u []) := by
      dsimp [uniformSplitRight, uniformSplitLeft]
      exact measurable_const.sub
        (measurable_const.min ((measurable_const.mul (measurable_pi_apply [])).nat_floor))
    have hpre : ∀ S : Set ℕ,
        (fun u : List Bool → ℝ ↦ uniformSplitCount (m + 1) u (true :: w)) ⁻¹' S =
          ⋃ r : ℕ, {u | uniformSplitRight (m + 1) (u []) = r} ∩
            ((fun (u : List Bool → ℝ) (y : List Bool) ↦ u (true :: y)) ⁻¹'
              ((fun v ↦ uniformSplitCount r v w) ⁻¹' S)) := by
      intro S; ext u; simp [uniformSplitCount]
    refine fun S _ ↦ (hpre S) ▸ MeasurableSet.iUnion fun r ↦
      (hR (MeasurableSet.singleton r)).inter ?_
    exact (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (true :: y))
      (measurable_uniformSplitCount w r .of_discrete)

/-- Measurability of `u ↦ uniformPathWeight u w`. -/
theorem measurable_uniformPathWeight : ∀ w : List Bool,
    Measurable fun u : List Bool → ℝ ↦ uniformPathWeight u w
  | [] => measurable_const
  | false :: w =>
    (measurable_pi_apply []).mul
      ((measurable_uniformPathWeight w).comp
        (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (false :: y)))
  | true :: w =>
    (measurable_const.sub (measurable_pi_apply [])).mul
      ((measurable_uniformPathWeight w).comp
        (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (true :: y)))

private def blockIndexEquiv (L : ℕ) :
    ((b : Bool) × (if b then (Fin L → Bool) × List Bool
      else (k : Fin L) × (Fin k.1 → Bool))) ≃ List Bool where
  toFun
    | ⟨false, ⟨_, f⟩⟩ => List.ofFn f
    | ⟨true, ⟨w, y⟩⟩ => List.ofFn w ++ y
  invFun v :=
    if hv : v.length < L then
      ⟨false, ⟨⟨v.length, hv⟩, fun i ↦ v[i.1]'i.2⟩⟩
    else
      ⟨true, ⟨fun i : Fin L ↦ v[i.1]'(by omega), v.drop L⟩⟩
  left_inv := by
    rintro ⟨b, p⟩
    cases b
    · rcases p with ⟨⟨k, hk⟩, f⟩
      have hlen : (List.ofFn f).length < L := by simp [hk]
      simp only [hlen, ↓reduceDIte]
      congr 1
      have haux : ∀ (m : ℕ) (hm : m < L) (hmk : m = k) (g : Fin m → Bool)
          (_ : ∀ i : Fin m, g i = f ⟨i.1, hmk ▸ i.2⟩),
          (⟨⟨m, hm⟩, g⟩ : (n : Fin L) × (Fin n.1 → Bool)) = ⟨⟨k, hk⟩, f⟩ := by
        rintro _ hm rfl g hg
        congr 1
        funext i
        exact hg i
      exact haux (List.ofFn f).length hlen List.length_ofFn
        (fun i ↦ (List.ofFn f)[i.1]'i.2) fun i ↦ by simp
    · rcases p with ⟨w, y⟩
      have hlen : ¬ (List.ofFn w ++ y).length < L := by simp
      simp only [hlen, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq, true_and]
      refine Prod.ext ?_ ?_
      · funext i
        dsimp only
        rw [List.getElem_append_left (by simp)]
        simp
      · rw [List.drop_append_of_le_length (by simp)]
        simp
  right_inv v := by
    by_cases hv : v.length < L
    · simp only [hv, ↓reduceDIte]
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    · simp only [hv, ↓reduceDIte]
      have hle : L ≤ v.length := not_lt.mp hv
      have htake : (List.ofFn fun i : Fin L ↦ v[i.1]'(by omega)) = v.take L :=
        List.ext_getElem (by simp [hle]) fun i hi1 hi2 ↦ by simp
      rw [htake, List.take_append_drop]

private def piBoolMeasurableEquiv (α : Bool → Type*) [∀ b, MeasurableSpace (α b)] :
    ((b : Bool) → α b) ≃ᵐ α false × α true where
  toFun f := (f false, f true)
  invFun p b := Bool.rec p.1 p.2 b
  left_inv f := by ext b; cases b <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  measurable_invFun := measurable_pi_iff.mpr fun b ↦ by cases b <;> dsimp <;> fun_prop

private lemma map_piBoolMeasurableEquiv {α : Bool → Type*} [∀ b, MeasurableSpace (α b)]
    (μ : (b : Bool) → Measure (α b)) [∀ b, IsProbabilityMeasure (μ b)] :
    (Measure.pi μ).map (piBoolMeasurableEquiv α) = (μ false).prod (μ true) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (piBoolMeasurableEquiv α).measurable (hs.prod ht)]
  have hpre : (piBoolMeasurableEquiv α) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun b ↦ Bool.rec s t b) := by
    ext f
    simp only [mem_preimage, mem_prod, mem_univ_pi, piBoolMeasurableEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    exact ⟨fun ⟨hf, ht⟩ b ↦ by cases b; exacts [hf, ht], fun h ↦ ⟨h false, h true⟩⟩
  rw [hpre, Measure.pi_pi]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.prod_pair Bool.false_ne_true]

/-- Independence of depth-`< L` coordinates and the `2^L` shifted subtrees at depth `L`. -/
theorem map_blockSplit_uniformSplitSpaceMeasure (L : ℕ) :
    uniformSplitSpaceMeasure.map
      (fun u : List Bool → ℝ ↦
        ((fun p : (k : Fin L) × (Fin k.1 → Bool) ↦ u (List.ofFn p.2)),
          (fun (w : Fin L → Bool) (y : List Bool) ↦ u (List.ofFn w ++ y)))) =
      (Measure.pi fun _ : (k : Fin L) × (Fin k.1 → Bool) ↦ uniformSplitUnitMeasure).prod
        (Measure.pi fun _ : Fin L → Bool ↦ uniformSplitSpaceMeasure) := by
  let κ : Bool → Type := fun b ↦
    if b then (Fin L → Bool) × List Bool else (k : Fin L) × (Fin k.1 → Bool)
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : (b : Bool) × κ b ↦ ℝ) (blockIndexEquiv L).symm
  have h1 : uniformSplitSpaceMeasure.map e₁ =
      Measure.infinitePi (fun q : (b : Bool) × κ b ↦ uniformSplitUnitMeasure) := by
    dsimp [uniformSplitSpaceMeasure, e₁]
    exact Measure.infinitePi_map_piCongrLeft
      (fun _ : (b : Bool) × κ b ↦ uniformSplitUnitMeasure) (blockIndexEquiv L).symm
  let e₂ := MeasurableEquiv.piCurry (fun (b : Bool) (_ : κ b) ↦ ℝ)
  have h2 : (Measure.infinitePi (fun q : (b : Bool) × κ b ↦ uniformSplitUnitMeasure)).map e₂ =
      Measure.infinitePi
        (fun b : Bool ↦ Measure.infinitePi fun _ : κ b ↦ uniformSplitUnitMeasure) :=
    Measure.infinitePi_map_piCurry (fun (b : Bool) (_ : κ b) ↦ uniformSplitUnitMeasure)
  have h3_eq : Measure.infinitePi
      (fun b : Bool ↦ Measure.infinitePi fun _ : κ b ↦ uniformSplitUnitMeasure) =
      Measure.pi (fun b : Bool ↦ Measure.infinitePi fun _ : κ b ↦ uniformSplitUnitMeasure) :=
    Measure.infinitePi_eq_pi _
  let μB : (b : Bool) → Measure (κ b → ℝ) := fun b ↦
    Measure.infinitePi fun _ : κ b ↦ uniformSplitUnitMeasure
  let e₃ : ((b : Bool) → κ b → ℝ) ≃ᵐ (κ false → ℝ) × (κ true → ℝ) :=
    piBoolMeasurableEquiv (fun b ↦ κ b → ℝ)
  have h3 : (Measure.pi μB).map e₃ = (μB false).prod (μB true) :=
    map_piBoolMeasurableEquiv μB
  have h_false :
      μB false = Measure.pi fun _ : (k : Fin L) × (Fin k.1 → Bool) ↦ uniformSplitUnitMeasure := by
    dsimp [μB, κ]
    exact Measure.infinitePi_eq_pi _
  let e₄ := MeasurableEquiv.curry (Fin L → Bool) (List Bool) ℝ
  have h_true : (μB true).map e₄ = Measure.pi fun _ : Fin L → Bool ↦ uniformSplitSpaceMeasure := by
    dsimp [μB, κ, e₄]
    exact (Measure.infinitePi_map_curry
      (fun (_ : Fin L → Bool) (_ : List Bool) ↦ uniformSplitUnitMeasure)).trans
      (Measure.infinitePi_eq_pi _)
  let Φ : (List Bool → ℝ) →
      ((k : Fin L) × (Fin k.1 → Bool) → ℝ) × ((Fin L → Bool) → List Bool → ℝ) :=
    (Prod.map id ⇑e₄) ∘ ⇑e₃ ∘ ⇑e₂ ∘ ⇑e₁
  have hΦ_eq : (fun u : List Bool → ℝ ↦
      ((fun p : (k : Fin L) × (Fin k.1 → Bool) ↦ u (List.ofFn p.2)),
        (fun (w : Fin L → Bool) (y : List Bool) ↦ u (List.ofFn w ++ y)))) = Φ := by
    have he₁ (u : List Bool → ℝ) (q : (b : Bool) × κ b) :
        e₁ u q = u (blockIndexEquiv L q) := by
      dsimp only [e₁]
      conv_lhs => rw [← (blockIndexEquiv L).symm_apply_apply q]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    ext u p
    · exact (he₁ u ⟨false, p⟩).symm
    · rename_i y
      exact (he₁ u ⟨true, (p, y)⟩).symm
  rw [hΦ_eq]
  dsimp [Φ]
  rw [← Measure.map_map (measurable_id.prodMap e₄.measurable)
      (e₃.measurable.comp (e₂.measurable.comp e₁.measurable)),
    ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
    ← Measure.map_map e₂.measurable e₁.measurable,
    h1, h2, h3_eq, h3, ← Measure.map_prod_map _ _ measurable_id e₄.measurable,
    Measure.map_id, h_false, h_true]

private lemma map_rootSplit_uniformSplitSpaceMeasure :
    uniformSplitSpaceMeasure.map
      (fun u : List Bool → ℝ ↦
        (u [], (fun y ↦ u (false :: y), fun y ↦ u (true :: y)))) =
      uniformSplitUnitMeasure.prod (uniformSplitSpaceMeasure.prod uniformSplitSpaceMeasure) := by
  have h1 := map_blockSplit_uniformSplitSpaceMeasure 1
  let p₀ : (k : Fin 1) × (Fin k.1 → Bool) := ⟨⟨0, zero_lt_one⟩, Fin.elim0⟩
  have hp₀_uniq : Unique ((k : Fin 1) × (Fin k.1 → Bool)) :=
    { default := p₀
      uniq := fun ⟨⟨k, hk⟩, f⟩ ↦ by
        have hk0 : k = 0 := by omega
        subst hk0
        congr 1
        ext i; exact Fin.elim0 i }
  let gL : ((k : Fin 1) × (Fin k.1 → Bool) → ℝ) → ℝ := fun f ↦ f p₀
  have hgL : (Measure.pi fun _ : (k : Fin 1) × (Fin k.1 → Bool) ↦
      uniformSplitUnitMeasure).map gL = uniformSplitUnitMeasure :=
    (MeasureTheory.measurePreserving_eval (fun _ ↦ uniformSplitUnitMeasure) p₀).map_eq
  let eB : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  let gR : ((Fin 1 → Bool) → List Bool → ℝ) → (List Bool → ℝ) × (List Bool → ℝ) :=
    fun F ↦ (F (eB false), F (eB true))
  have hgR : (Measure.pi fun _ : Fin 1 → Bool ↦ uniformSplitSpaceMeasure).map gR =
      uniformSplitSpaceMeasure.prod uniformSplitSpaceMeasure := by
    let eC := MeasurableEquiv.piCongrLeft (fun _ : Bool ↦ List Bool → ℝ) eB.symm
    let eP := piBoolMeasurableEquiv fun _ : Bool ↦ List Bool → ℝ
    have hc' : (Measure.pi fun _ : Fin 1 → Bool ↦ uniformSplitSpaceMeasure).map eC =
        Measure.pi fun _ : Bool ↦ uniformSplitSpaceMeasure :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Bool ↦ uniformSplitSpaceMeasure) eB.symm).map_eq
    have hb := map_piBoolMeasurableEquiv (fun _ : Bool ↦ uniformSplitSpaceMeasure)
    have hcomp : gR = ⇑eP ∘ ⇑eC := by
      ext F y <;> simp [gR, eP, eC, piBoolMeasurableEquiv,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp, ← Measure.map_map eP.measurable eC.measurable, hc', hb]
  have htot : (fun u : List Bool → ℝ ↦
      (u [], (fun y ↦ u (false :: y), fun y ↦ u (true :: y)))) =
      (Prod.map gL gR) ∘ (fun u : List Bool → ℝ ↦
        ((fun p : (k : Fin 1) × (Fin k.1 → Bool) ↦ u (List.ofFn p.2)),
          (fun (w : Fin 1 → Bool) (y : List Bool) ↦ u (List.ofFn w ++ y)))) := by
    ext u
    · simp [gL, p₀]
    · simp [gR, eB]
    · simp [gR, eB]
  have hgR_meas : Measurable gR :=
    ((measurable_pi_apply (eB false)).prodMk (measurable_pi_apply (eB true)))
  rw [htot, ← Measure.map_map ((measurable_pi_apply p₀).prodMap hgR_meas) (by fun_prop), h1,
    ← Measure.map_prod_map _ _ (measurable_pi_apply p₀) hgR_meas, hgL, hgR]

private lemma unitMeas_splitLeft_eq (m : ℕ) {r : ℕ} (hr : r ≤ m) :
    uniformSplitUnitMeasure {x : ℝ | uniformSplitLeft (m + 1) x = r} =
      ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hres : uniformSplitUnitMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [hres, Measure.restrict_apply' measurableSet_Ioo]
  let a : ℝ := (r : ℝ) / ((m + 1 : ℕ) : ℝ)
  let b : ℝ := ((r + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hlo_inc : Set.Ioo a b ⊆ {x : ℝ | uniformSplitLeft (m + 1) x = r} ∩ Set.Ioo (0 : ℝ) 1 := by
    intro x ⟨hax, hxb⟩
    have hx0 : 0 < x := lt_of_le_of_lt (by dsimp [a]; positivity) hax
    have hx1 : x < 1 := hxb.trans_le
      ((div_le_one hm1).mpr (by exact_mod_cast (by omega : r + 1 ≤ m + 1)))
    refine ⟨?_, hx0, hx1⟩
    simp only [mem_ofPred, uniformSplitLeft]
    have hfl : ⌊((m + 1 : ℕ) : ℝ) * x⌋₊ = r := by
      refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
      · exact (div_le_iff₀ hm1).mp hax.le |>.trans_eq (mul_comm _ _)
      · have hxb' := (lt_div_iff₀ hm1).mp hxb
        push_cast at hxb' ⊢
        linarith
    rw [hfl, Nat.add_sub_cancel, min_eq_right hr]
  have hhi_inc : {x : ℝ | uniformSplitLeft (m + 1) x = r} ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc a b := by
    intro x ⟨heq, hx0, hx1⟩
    simp only [mem_ofPred, uniformSplitLeft] at heq
    refine ⟨?_, ?_⟩
    · have hge : r ≤ ⌊((m + 1 : ℕ) : ℝ) * x⌋₊ := by omega
      rw [div_le_iff₀ hm1, mul_comm]
      exact (Nat.le_floor_iff (by positivity)).mp hge
    · rcases lt_or_eq_of_le hr with hrm | hr_eq
      · have hfl : ⌊((m + 1 : ℕ) : ℝ) * x⌋₊ = r := by omega
        have hlt := ((Nat.floor_eq_iff (by positivity)).mp hfl).2
        rw [le_div_iff₀ hm1]
        push_cast at hlt ⊢
        linarith
      · subst hr_eq
        have hb1 : b = 1 := div_self hm1.ne'
        rw [hb1]
        exact hx1.le
  have hdiff : b - a = 1 / ((m + 1 : ℕ) : ℝ) := by
    dsimp [a, b]
    push_cast
    ring
  refine le_antisymm ?_ ?_
  · exact (measure_mono hhi_inc).trans_eq (by rw [Real.volume_Icc, hdiff])
  · exact (by rw [Real.volume_Ioo, hdiff] : ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) =
      volume (Set.Ioo a b)).trans_le (measure_mono hlo_inc)

private def liftLowerPerm {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin r.1)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x.1 < r.1 then ⟨(π ⟨x.1, hx⟩).1, lt_trans (π ⟨x.1, hx⟩).2 r.2⟩ else x
  invFun x := if hx : x.1 < r.1 then ⟨(π⁻¹ ⟨x.1, hx⟩).1, lt_trans (π⁻¹ ⟨x.1, hx⟩).2 r.2⟩ else x
  left_inv x := by
    by_cases hx : x.1 < r.1
    · simp [hx]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.1 < r.1
    · simp [hx]
    · simp [hx]

private def liftUpperPerm {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin (m - r.1))) :
    Equiv.Perm (Fin (m + 1)) where
  toFun x :=
    if hx : r.1 < x.1 then
      ⟨r.1 + 1 + (π ⟨x.1 - (r.1 + 1), by omega⟩).1, by omega⟩
    else x
  invFun x :=
    if hx : r.1 < x.1 then
      ⟨r.1 + 1 + (π⁻¹ ⟨x.1 - (r.1 + 1), by omega⟩).1, by omega⟩
    else x
  left_inv x := by
    by_cases hx : r.1 < x.1
    · have hx' : r.1 < r.1 + 1 + (π ⟨x.1 - (r.1 + 1), by omega⟩).1 := by omega
      simp only [hx, ↓reduceDIte, hx']
      ext; simp; omega
    · simp [hx]
  right_inv x := by
    by_cases hx : r.1 < x.1
    · have hx' : r.1 < r.1 + 1 + (π⁻¹ ⟨x.1 - (r.1 + 1), by omega⟩).1 := by omega
      simp only [hx, ↓reduceDIte, hx']
      ext; simp; omega
    · simp [hx]

private def liftBothPerm {m : ℕ} (r : Fin (m + 1)) (πL : Equiv.Perm (Fin r.1))
    (πR : Equiv.Perm (Fin (m - r.1))) : Equiv.Perm (Fin (m + 1)) :=
  liftLowerPerm r πL * liftUpperPerm r πR

private lemma liftLowerPerm_apply {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin r.1))
    (x : Fin (m + 1)) :
    liftLowerPerm r π x =
      if hx : x.1 < r.1 then ⟨(π ⟨x.1, hx⟩).1, lt_trans (π ⟨x.1, hx⟩).2 r.2⟩ else x :=
  rfl

private lemma liftUpperPerm_apply {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin (m - r.1)))
    (x : Fin (m + 1)) :
    liftUpperPerm r π x =
      if hx : r.1 < x.1 then ⟨r.1 + 1 + (π ⟨x.1 - (r.1 + 1), by omega⟩).1, by omega⟩ else x :=
  rfl

private lemma liftBothPerm_apply_lt {m : ℕ} (r : Fin (m + 1)) (πL : Equiv.Perm (Fin r.1))
    (πR : Equiv.Perm (Fin (m - r.1))) {x : Fin (m + 1)} (hx : x.1 < r.1) :
    liftBothPerm r πL πR x = ⟨(πL ⟨x.1, hx⟩).1, lt_trans (πL ⟨x.1, hx⟩).2 r.2⟩ := by
  have hnot : ¬ r.1 < x.1 := by omega
  change liftLowerPerm r πL (liftUpperPerm r πR x) = _
  rw [liftUpperPerm_apply]
  simp only [hnot, ↓reduceDIte, liftLowerPerm_apply, hx]

private lemma liftBothPerm_apply_eq {m : ℕ} (r : Fin (m + 1)) (πL : Equiv.Perm (Fin r.1))
    (πR : Equiv.Perm (Fin (m - r.1))) :
    liftBothPerm r πL πR r = r := by
  have hnot : ¬ r.1 < r.1 := lt_irrefl _
  change liftLowerPerm r πL (liftUpperPerm r πR r) = r
  rw [liftUpperPerm_apply]
  simp only [hnot, ↓reduceDIte, liftLowerPerm_apply]

private lemma liftBothPerm_apply_gt {m : ℕ} (r : Fin (m + 1)) (πL : Equiv.Perm (Fin r.1))
    (πR : Equiv.Perm (Fin (m - r.1))) {x : Fin (m + 1)} (hx : r.1 < x.1) :
    liftBothPerm r πL πR x =
      ⟨r.1 + 1 + (πR ⟨x.1 - (r.1 + 1), by omega⟩).1, by omega⟩ := by
  have hnot : ¬ r.1 + 1 + (πR ⟨x.1 - (r.1 + 1), by omega⟩).1 < r.1 := by omega
  change liftLowerPerm r πL (liftUpperPerm r πR x) = _
  rw [liftUpperPerm_apply]
  simp only [hx, ↓reduceDIte, liftLowerPerm_apply, hnot]

private noncomputable def wordsOfLen (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

private lemma mem_wordsOfLen {k : ℕ} {w : List Bool} : w ∈ wordsOfLen k ↔ w.length = k := by
  simp only [wordsOfLen, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ List.length_ofFn, fun hlen ↦ ?_⟩
  exact ⟨fun i : Fin k ↦ w[i.1]'(by omega),
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp⟩

/-- Coupling identity between uniform permutation BSTs and the infinite uniform split tree. -/
theorem uniformMeasure_subtreeCount_bstOfPerm_eq_zero_eq_uniformSplitSpace
    (k m : ℕ) :
    (Equiv.Perm.uniformMeasure (Fin m)).real
      {σ | ∀ w : List Bool, w.length = k → (bstOfPerm σ).subtreeCount w = 0} =
      uniformSplitSpaceMeasure.real
        {u | ∀ w : List Bool, w.length = k → uniformSplitCount m u w = 0} := by
  simp_rw [← mem_wordsOfLen]
  induction k generalizing m with
  | zero =>
    have hw0 : wordsOfLen 0 = {[]} := by
      ext w; simp [mem_wordsOfLen]
    rw [hw0]
    rcases m with _ | m'
    · have h1 : {σ : Equiv.Perm (Fin 0) | ∀ w ∈ ({[]} : Finset (List Bool)),
          (bstOfPerm σ).subtreeCount w = 0} = Set.univ := by ext σ; simp
      have h2 : {u : List Bool → ℝ | ∀ w ∈ ({[]} : Finset (List Bool)),
          uniformSplitCount 0 u w = 0} = Set.univ := by ext u; simp [uniformSplitCount]
      rw [h1, h2, probReal_univ, probReal_univ]
    · have h1 : {σ : Equiv.Perm (Fin (m' + 1)) | ∀ w ∈ ({[]} : Finset (List Bool)),
          (bstOfPerm σ).subtreeCount w = 0} = ∅ := by ext σ; simp
      have h2 : {u : List Bool → ℝ | ∀ w ∈ ({[]} : Finset (List Bool)),
          uniformSplitCount (m' + 1) u w = 0} = ∅ := by ext u; simp [uniformSplitCount]
      rw [h1, h2, measureReal_empty, measureReal_empty]
  | succ k ih =>
    rcases m with _ | m
    · have h1 : {σ : Equiv.Perm (Fin 0) | ∀ w ∈ wordsOfLen (k + 1),
          (bstOfPerm σ).subtreeCount w = 0} = Set.univ := by
        ext σ; simp [bstOfPerm_def]
      have h2 : {u : List Bool → ℝ | ∀ w ∈ wordsOfLen (k + 1),
          uniformSplitCount 0 u w = 0} = Set.univ := by
        ext u
        simp only [mem_ofPred, mem_univ, iff_true]
        intro w hw
        rcases w with _ | ⟨b, v⟩
        · have := mem_wordsOfLen.mp hw; simp at this
        · rfl
      rw [h1, h2, probReal_univ, probReal_univ]
    · have hw_succ : ∀ P : List Bool → Prop,
          (∀ w ∈ wordsOfLen (k + 1), P w) ↔
            (∀ v ∈ wordsOfLen k, P (false :: v)) ∧ (∀ v ∈ wordsOfLen k, P (true :: v)) := by
        intro P
        simp only [mem_wordsOfLen]
        constructor
        · intro h
          exact ⟨fun v hv ↦ h (false :: v) (by simp [hv]),
            fun v hv ↦ h (true :: v) (by simp [hv])⟩
        · rintro ⟨hL, hR⟩ w hw
          rcases w with _ | ⟨b, v⟩
          · simp at hw
          · cases b
            · exact hL v (by simpa using hw)
            · exact hR v (by simpa using hw)
      -- Split-tree recurrence
      let ES (n : ℕ) : Set (List Bool → ℝ) := {u | ∀ v ∈ wordsOfLen k, uniformSplitCount n u v = 0}
      have hES_meas (n : ℕ) : MeasurableSet (ES n) := by
        have heq : ES n = ⋂ v ∈ wordsOfLen k, (fun u ↦ uniformSplitCount n u v) ⁻¹' {0} := by
          ext u; simp [ES]
        rw [heq]
        exact Finset.measurableSet_biInter _ fun v _ ↦
          measurable_uniformSplitCount v n (MeasurableSet.singleton 0)
      have hrhs_rec : uniformSplitSpaceMeasure.real
          {u | ∀ w ∈ wordsOfLen (k + 1), uniformSplitCount (m + 1) u w = 0} =
          (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ r ∈ Finset.range (m + 1),
            uniformSplitSpaceMeasure.real (ES r) * uniformSplitSpaceMeasure.real (ES (m - r)) := by
        let Φ : (List Bool → ℝ) → ℝ × ((List Bool → ℝ) × (List Bool → ℝ)) :=
          fun u ↦ (u [], (fun y ↦ u (false :: y), fun y ↦ u (true :: y)))
        let B : Set (ℝ × ((List Bool → ℝ) × (List Bool → ℝ))) :=
          ⋃ r ∈ Finset.range (m + 1),
            {x | uniformSplitLeft (m + 1) x = r} ×ˢ (ES r ×ˢ ES (m - r))
        have hB_pre :
            {u | ∀ w ∈ wordsOfLen (k + 1), uniformSplitCount (m + 1) u w = 0} = Φ ⁻¹' B := by
          ext u
          simp only [hw_succ, uniformSplitCount, mem_ofPred, mem_preimage, B, mem_iUnion,
            Finset.mem_range, exists_prop, mem_prod, Φ]
          constructor
          · rintro ⟨hL, hR⟩
            have hle : uniformSplitLeft (m + 1) (u []) ≤ m := by
              dsimp [uniformSplitLeft]; exact min_le_left _ _
            refine ⟨uniformSplitLeft (m + 1) (u []), by omega, rfl, hL, ?_⟩
            dsimp [ES]
            simpa [uniformSplitRight] using hR
          · rintro ⟨r, _, hr_eq, hL, hR⟩
            rw [hr_eq]
            dsimp [ES] at hL hR
            exact ⟨hL, by simpa [uniformSplitRight, hr_eq] using hR⟩
        have hSL_meas (r : ℕ) : MeasurableSet {x : ℝ | uniformSplitLeft (m + 1) x = r} := by
          dsimp [uniformSplitLeft]
          exact (measurable_const.min ((measurable_const.mul measurable_id).nat_floor))
            (MeasurableSet.singleton r)
        have hB_meas : MeasurableSet B :=
          Finset.measurableSet_biUnion _ fun r _ ↦
            (hSL_meas r).prod ((hES_meas r).prod (hES_meas (m - r)))
        have hB_disj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
            (fun r ↦ {x : ℝ | uniformSplitLeft (m + 1) x = r} ×ˢ (ES r ×ˢ ES (m - r))) := by
          intro r₁ _ r₂ _ hne
          simp only [Function.onFun, Set.disjoint_left]
          intro p hp1 hp2
          exact hne (hp1.1.symm.trans hp2.1)
        have hprob_eq : uniformSplitSpaceMeasure (Φ ⁻¹' B) =
            (uniformSplitUnitMeasure.prod
              (uniformSplitSpaceMeasure.prod uniformSplitSpaceMeasure)) B := by
          rw [← map_rootSplit_uniformSplitSpaceMeasure, Measure.map_apply (by fun_prop) hB_meas]
        rw [hB_pre, measureReal_def, hprob_eq,
          measure_biUnion_finset hB_disj fun r _ ↦
            (hSL_meas r).prod ((hES_meas r).prod (hES_meas (m - r))),
          ENNReal.toReal_sum fun r _ ↦ measure_ne_top _ _]
        simp only [Measure.prod_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [unitMeas_splitLeft_eq m (by exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), measureReal_def, measureReal_def, one_div]
      -- Permutation recurrence
      let EP (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
        {σ | ∀ v ∈ wordsOfLen k, (bstOfPerm σ).subtreeCount v = 0}
      have hlhs_rec : (Equiv.Perm.uniformMeasure (Fin (m + 1))).real
          {σ | ∀ w ∈ wordsOfLen (k + 1), (bstOfPerm σ).subtreeCount w = 0} =
          (((m + 1 : ℕ) : ℝ)⁻¹) * ∑ r ∈ Finset.range (m + 1),
            (Equiv.Perm.uniformMeasure (Fin r)).real (EP r) *
              (Equiv.Perm.uniformMeasure (Fin (m - r))).real (EP (m - r)) := by
        classical
        let indicatorP (σ : Equiv.Perm (Fin (m + 1))) : ℝ :=
          if (∀ w ∈ wordsOfLen (k + 1), (bstOfPerm σ).subtreeCount w = 0) then 1 else 0
        have hintP : (Equiv.Perm.uniformMeasure (Fin (m + 1))).real
            {σ | ∀ w ∈ wordsOfLen (k + 1), (bstOfPerm σ).subtreeCount w = 0} =
            ∫ σ, indicatorP σ ∂(Equiv.Perm.uniformMeasure (Fin (m + 1))) := by
          rw [← integral_indicator_one (.of_discrete)]
          refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
          by_cases hσ : ∀ w ∈ wordsOfLen (k + 1), (bstOfPerm σ).subtreeCount w = 0 <;>
            simp [Set.indicator, indicatorP, hσ]
        rw [hintP, Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
        let fib (r : Fin (m + 1)) : Finset (Equiv.Perm (Fin (m + 1))) :=
          Finset.univ.filter fun σ ↦ σ 0 = r
        have hpart : ∑ σ : Equiv.Perm (Fin (m + 1)), indicatorP σ =
            ∑ r : Fin (m + 1), ∑ σ ∈ fib r, indicatorP σ :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        rw [hpart]
        have hfib_eq : ∀ r : Fin (m + 1),
            ∑ σ ∈ fib r, indicatorP σ =
              (m.factorial : ℝ) *
                ((Equiv.Perm.uniformMeasure (Fin r.1)).real (EP r.1) *
                  (Equiv.Perm.uniformMeasure (Fin (m - r.1))).real (EP (m - r.1))) := by
          intro r
          let embL : Fin r.1 ↪o Fin (m + 1) :=
            OrderEmbedding.ofStrictMono
              (fun j : Fin r.1 ↦ (⟨j.1, lt_trans j.2 r.2⟩ : Fin (m + 1))) fun _ _ hab ↦ hab
          let embR : Fin (m - r.1) ↪o Fin (m + 1) :=
            OrderEmbedding.ofStrictMono
              (fun j : Fin (m - r.1) ↦ (⟨r.1 + 1 + j.1, by omega⟩ : Fin (m + 1)))
              fun _ _ hab ↦ by simp only [Fin.lt_def] at hab ⊢; omega
          have hact : ∀ (πL : Equiv.Perm (Fin r.1)) (πR : Equiv.Perm (Fin (m - r.1)))
              (σ : Equiv.Perm (Fin (m + 1))),
              σ ∈ fib r → liftBothPerm r πL πR * σ ∈ fib r := by
            intro πL πR σ hσ
            have h0 : σ 0 = r := (Finset.mem_filter.mp hσ).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change liftBothPerm r πL πR (σ 0) = r
            rw [h0, liftBothPerm_apply_eq]
          have hmul_inv (πL : Equiv.Perm (Fin r.1)) (πR : Equiv.Perm (Fin (m - r.1))) :
              liftBothPerm r πL⁻¹ πR⁻¹ * liftBothPerm r πL πR = 1 ∧
                liftBothPerm r πL πR * liftBothPerm r πL⁻¹ πR⁻¹ = 1 := by
            refine ⟨?_, ?_⟩
            · ext x
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
              rcases lt_trichotomy x.1 r.1 with hlt | heq | hgt
              · rw [liftBothPerm_apply_lt r πL πR hlt,
                  liftBothPerm_apply_lt r πL⁻¹ πR⁻¹ (πL ⟨x.1, hlt⟩).2]
                simp
              · have hxr : x = r := Fin.ext heq
                rw [hxr, liftBothPerm_apply_eq, liftBothPerm_apply_eq]
              · have hgt1 : r.1 < r.1 + 1 + (πR ⟨x.1 - (r.1 + 1), by omega⟩).1 := by omega
                rw [liftBothPerm_apply_gt r πL πR hgt, liftBothPerm_apply_gt r πL⁻¹ πR⁻¹ hgt1]
                have harg :
                    (⟨r.1 + 1 + (πR ⟨x.1 - (r.1 + 1), by omega⟩).1 - (r.1 + 1), by omega⟩ :
                      Fin (m - r.1)) = πR ⟨x.1 - (r.1 + 1), by omega⟩ := by
                  ext; dsimp; omega
                change r.1 + 1 + (πR⁻¹ ⟨_, _⟩).1 = x.1
                rw [harg, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
                dsimp
                omega
            · ext x
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
              rcases lt_trichotomy x.1 r.1 with hlt | heq | hgt
              · rw [liftBothPerm_apply_lt r πL⁻¹ πR⁻¹ hlt,
                  liftBothPerm_apply_lt r πL πR (πL⁻¹ ⟨x.1, hlt⟩).2]
                simp
              · have hxr : x = r := Fin.ext heq
                rw [hxr, liftBothPerm_apply_eq, liftBothPerm_apply_eq]
              · have hgt2 : r.1 < r.1 + 1 + (πR⁻¹ ⟨x.1 - (r.1 + 1), by omega⟩).1 := by omega
                rw [liftBothPerm_apply_gt r πL⁻¹ πR⁻¹ hgt, liftBothPerm_apply_gt r πL πR hgt2]
                have harg :
                    (⟨r.1 + 1 + (πR⁻¹ ⟨x.1 - (r.1 + 1), by omega⟩).1 - (r.1 + 1), by omega⟩ :
                      Fin (m - r.1)) = πR⁻¹ ⟨x.1 - (r.1 + 1), by omega⟩ := by
                  ext; dsimp; omega
                change r.1 + 1 + (πR ⟨_, _⟩).1 = x.1
                rw [harg, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                dsimp
                omega
          have hbij_fib (πL : Equiv.Perm (Fin r.1)) (πR : Equiv.Perm (Fin (m - r.1))) :
              ∑ σ ∈ fib r, indicatorP σ =
                ∑ σ ∈ fib r, indicatorP (liftBothPerm r πL πR * σ) := by
            obtain ⟨hinv1, hinv2⟩ := hmul_inv πL πR
            refine Finset.sum_bij (fun σ _ ↦ liftBothPerm r πL⁻¹ πR⁻¹ * σ)
              (fun σ hσ ↦ hact πL⁻¹ πR⁻¹ σ hσ) (fun _ _ _ _ h ↦ mul_left_cancel h)
              (fun σ hσ ↦ ⟨liftBothPerm r πL πR * σ, hact πL πR σ hσ,
                by rw [← mul_assoc, hinv1, one_mul]⟩)
              (fun σ _ ↦ by rw [← mul_assoc, hinv2, one_mul])
          have hpt_avg : ∀ σ ∈ fib r,
              ∑ πL : Equiv.Perm (Fin r.1), ∑ πR : Equiv.Perm (Fin (m - r.1)),
                indicatorP (liftBothPerm r πL πR * σ) =
              ((r.1.factorial : ℝ) * ((m - r.1).factorial : ℝ)) *
                ((Equiv.Perm.uniformMeasure (Fin r.1)).real (EP r.1) *
                  (Equiv.Perm.uniformMeasure (Fin (m - r.1))).real (EP (m - r.1))) := by
            intro σ hσ
            have h0 : σ 0 = r := (Finset.mem_filter.mp hσ).2
            let tail : List (Fin (m + 1)) := List.ofFn fun i : Fin m ↦ σ i.succ
            let fltL := tail.filter (· < r)
            let fltR := tail.filter (r < ·)
            have hnd_tail : tail.Nodup :=
              List.nodup_ofFn.mpr (σ.injective.comp (Fin.succ_injective m))
            have hfltL_mem : ∀ x : Fin (m + 1), x ∈ fltL ↔ x.1 < r.1 := by
              intro x
              simp only [fltL, tail, List.mem_filter, List.mem_ofFn, decide_eq_true_eq, Fin.lt_def]
              refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ?_⟩
              have hne0 : σ⁻¹ x ≠ 0 := fun h ↦ by
                have : x = r := by rw [← h0, ← h]; simp
                rw [this] at hx; exact lt_irrefl _ hx
              exact ⟨⟨(σ⁻¹ x).pred hne0, by simp⟩, hx⟩
            have hfltR_mem : ∀ x : Fin (m + 1), x ∈ fltR ↔ r.1 < x.1 := by
              intro x
              simp only [fltR, tail, List.mem_filter, List.mem_ofFn, decide_eq_true_eq, Fin.lt_def]
              refine ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ?_⟩
              have hne0 : σ⁻¹ x ≠ 0 := fun h ↦ by
                have : x = r := by rw [← h0, ← h]; simp
                rw [this] at hx; exact lt_irrefl _ hx
              exact ⟨⟨(σ⁻¹ x).pred hne0, by simp⟩, hx⟩
            let fltL' : List (Fin r.1) :=
              fltL.pmap (fun x hx ↦ ⟨x.1, hx⟩) fun x hx ↦ (hfltL_mem x).mp hx
            have hfltL'_map : fltL'.map embL = fltL := by
              dsimp [fltL']; rw [List.map_pmap]
              exact List.pmap_eq_self.mpr fun x _ ↦ Fin.ext rfl
            have hfltL'_nd : fltL'.Nodup := by
              have hnd : fltL.Nodup := hnd_tail.filter _
              rw [← hfltL'_map] at hnd
              exact hnd.of_map _
            have hfltL'_len : fltL'.length = r.1 := by
              have hsub : fltL'.toFinset = Finset.univ := by
                ext j; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, fltL',
                  List.mem_pmap]
                exact ⟨embL j, (hfltL_mem (embL j)).mpr j.2, Fin.ext rfl⟩
              have hc := congrArg Finset.card hsub
              rwa [List.toFinset_card_of_nodup hfltL'_nd, Finset.card_univ, Fintype.card_fin] at hc
            let τL : Equiv.Perm (Fin r.1) := Equiv.ofBijective
              (fun i : Fin r.1 ↦ fltL'[i.1]'(by omega))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun i j hij ↦ by
                  have hinj := List.nodup_iff_injective_getElem.mp hfltL'_nd
                  exact Fin.ext (Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)),
                  by simp⟩)
            have hfltL_eq : fltL = (List.ofFn τL).map embL := by
              rw [← hfltL'_map]; congr 1
              exact List.ext_getElem (by simp [hfltL'_len]) fun i _ _ ↦ by simp [τL]
            let fltR' : List (Fin (m - r.1)) :=
              fltR.pmap (fun x hx ↦ ⟨x.1 - (r.1 + 1), by omega⟩) fun x hx ↦ (hfltR_mem x).mp hx
            have hfltR'_map : fltR'.map embR = fltR := by
              dsimp [fltR']; rw [List.map_pmap]
              refine List.pmap_eq_self.mpr fun x hx ↦ ?_
              have hgt := (hfltR_mem x).mp hx
              exact Fin.ext (by change r.1 + 1 + (x.1 - (r.1 + 1)) = x.1; omega)
            have hfltR'_nd : fltR'.Nodup := by
              have hnd : fltR.Nodup := hnd_tail.filter _
              rw [← hfltR'_map] at hnd
              exact hnd.of_map _
            have hfltR'_len : fltR'.length = m - r.1 := by
              have hsub : fltR'.toFinset = Finset.univ := by
                ext j; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, fltR',
                  List.mem_pmap]
                exact ⟨embR j, (hfltR_mem (embR j)).mpr (by change r.1 < r.1 + 1 + j.1; omega),
                  Fin.ext (by change (r.1 + 1 + j.1) - (r.1 + 1) = j.1; omega)⟩
              have hc := congrArg Finset.card hsub
              rwa [List.toFinset_card_of_nodup hfltR'_nd, Finset.card_univ, Fintype.card_fin] at hc
            let τR : Equiv.Perm (Fin (m - r.1)) := Equiv.ofBijective
              (fun i : Fin (m - r.1) ↦ fltR'[i.1]'(by omega))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun i j hij ↦ by
                  have hinj := List.nodup_iff_injective_getElem.mp hfltR'_nd
                  exact Fin.ext (Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij)),
                  by simp⟩)
            have hfltR_eq : fltR = (List.ofFn τR).map embR := by
              rw [← hfltR'_map]; congr 1
              exact List.ext_getElem (by simp [hfltR'_len]) fun i _ _ ↦ by simp [τR]
            have hind_split (πL : Equiv.Perm (Fin r.1)) (πR : Equiv.Perm (Fin (m - r.1))) :
                indicatorP (liftBothPerm r πL πR * σ) =
                  (if πL * τL ∈ EP r.1 then (1 : ℝ) else 0) *
                    (if πR * τR ∈ EP (m - r.1) then (1 : ℝ) else 0) := by
              have hroot : (liftBothPerm r πL πR * σ) 0 = r := by
                change liftBothPerm r πL πR (σ 0) = r
                rw [h0, liftBothPerm_apply_eq]
              have hL_sub : ∀ v, (bstOfPerm (liftBothPerm r πL πR * σ)).subtreeCount (false :: v) =
                  (bstOfPerm (πL * τL)).subtreeCount v := by
                intro v
                rw [bstOfPerm_def, BinaryTree.ofTuple_def, List.ofFn_succ, hroot,
                  BinaryTree.ofSeq_cons, BinaryTree.subtreeCount_node_false]
                have hofFn : (List.ofFn fun i : Fin m ↦ (liftBothPerm r πL πR * σ) i.succ) =
                    tail.map (liftBothPerm r πL πR) := by dsimp [tail]; rw [List.map_ofFn]; rfl
                have hfc : (tail.map (liftBothPerm r πL πR)).filter (· < r) =
                    (List.ofFn (πL * τL)).map embL := by
                  rw [List.filter_map]
                  have h1 : tail.filter ((· < r) ∘ liftBothPerm r πL πR) = fltL := by
                    refine List.filter_congr fun x _ ↦ decide_eq_decide.mpr ?_
                    rcases lt_trichotomy x.1 r.1 with hlt | heq | hgt
                    · rw [liftBothPerm_apply_lt r πL πR hlt, Fin.lt_def, Fin.lt_def]
                      exact ⟨fun _ ↦ hlt, fun _ ↦ (πL ⟨x.1, hlt⟩).2⟩
                    · have hxr : x = r := Fin.ext heq; subst hxr
                      simp [liftBothPerm_apply_eq]
                    · rw [liftBothPerm_apply_gt r πL πR hgt, Fin.lt_def, Fin.lt_def]
                      dsimp only
                      omega
                  rw [h1, hfltL_eq, List.map_map, List.map_ofFn, List.map_ofFn]
                  congr 1; funext i
                  change liftBothPerm r πL πR (embL (τL i)) = embL (πL (τL i))
                  rw [liftBothPerm_apply_lt _ _ _ (τL i).2]; rfl
                rw [hofFn, hfc,
                  BinaryTree.ofSeq_map_of_strictMonoOn (embL.strictMono.strictMonoOn _),
                  BinaryTree.subtreeCount_map, bstOfPerm_def, BinaryTree.ofTuple_def]
              have hR_sub : ∀ v, (bstOfPerm (liftBothPerm r πL πR * σ)).subtreeCount (true :: v) =
                  (bstOfPerm (πR * τR)).subtreeCount v := by
                intro v
                rw [bstOfPerm_def, BinaryTree.ofTuple_def, List.ofFn_succ, hroot,
                  BinaryTree.ofSeq_cons, BinaryTree.subtreeCount_node_true]
                have hofFn : (List.ofFn fun i : Fin m ↦ (liftBothPerm r πL πR * σ) i.succ) =
                    tail.map (liftBothPerm r πL πR) := by dsimp [tail]; rw [List.map_ofFn]; rfl
                have hfc : (tail.map (liftBothPerm r πL πR)).filter (r < ·) =
                    (List.ofFn (πR * τR)).map embR := by
                  rw [List.filter_map]
                  have h1 : tail.filter ((r < ·) ∘ liftBothPerm r πL πR) = fltR := by
                    refine List.filter_congr fun x _ ↦ decide_eq_decide.mpr ?_
                    rcases lt_trichotomy x.1 r.1 with hlt | heq | hgt
                    · rw [liftBothPerm_apply_lt r πL πR hlt, Fin.lt_def, Fin.lt_def]
                      dsimp only
                      exact ⟨fun h ↦ absurd h (not_lt_of_gt (πL ⟨x.1, hlt⟩).2),
                        fun h ↦ absurd h (not_lt_of_gt hlt)⟩
                    · have hxr : x = r := Fin.ext heq; subst hxr
                      simp [liftBothPerm_apply_eq]
                    · rw [liftBothPerm_apply_gt r πL πR hgt, Fin.lt_def, Fin.lt_def]
                      dsimp only
                      omega
                  rw [h1, hfltR_eq, List.map_map, List.map_ofFn, List.map_ofFn]
                  congr 1; funext i
                  change liftBothPerm r πL πR (embR (τR i)) = embR (πR (τR i))
                  have hgt : r.1 < (embR (τR i)).1 := by change r.1 < r.1 + 1 + (τR i).1; omega
                  rw [liftBothPerm_apply_gt r πL πR hgt]
                  refine Fin.ext ?_
                  change r.1 + 1 + (πR ⟨(r.1 + 1 + (τR i).1) - (r.1 + 1), _⟩).1 =
                    r.1 + 1 + (πR (τR i)).1
                  simp
                rw [hofFn, hfc,
                  BinaryTree.ofSeq_map_of_strictMonoOn (embR.strictMono.strictMonoOn _),
                  BinaryTree.subtreeCount_map, bstOfPerm_def, BinaryTree.ofTuple_def]
              dsimp [indicatorP]
              rw [hw_succ]
              simp_rw [hL_sub, hR_sub]
              change (if πL * τL ∈ EP r.1 ∧ πR * τR ∈ EP (m - r.1) then (1 : ℝ) else 0) = _
              by_cases h1 : πL * τL ∈ EP r.1 <;> by_cases h2 : πR * τR ∈ EP (m - r.1) <;>
                simp [h1, h2]
            simp_rw [hind_split, ← Finset.mul_sum, ← Finset.sum_mul]
            have hsL : (∑ πL : Equiv.Perm (Fin r.1),
                  if πL * τL ∈ EP r.1 then (1 : ℝ) else 0) =
                ∑ π : Equiv.Perm (Fin r.1), if π ∈ EP r.1 then (1 : ℝ) else 0 :=
              Fintype.sum_equiv (Equiv.mulRight τL) _ _ fun _ ↦ rfl
            have hsR : (∑ πR : Equiv.Perm (Fin (m - r.1)),
                  if πR * τR ∈ EP (m - r.1) then (1 : ℝ) else 0) =
                ∑ π : Equiv.Perm (Fin (m - r.1)), if π ∈ EP (m - r.1) then (1 : ℝ) else 0 :=
              Fintype.sum_equiv (Equiv.mulRight τR) _ _ fun _ ↦ rfl
            rw [hsL, hsR]
            have hEL : ∑ π : Equiv.Perm (Fin r.1), (if π ∈ EP r.1 then (1 : ℝ) else 0) =
                (r.1.factorial : ℝ) * (Equiv.Perm.uniformMeasure (Fin r.1)).real (EP r.1) := by
              have hi : (Equiv.Perm.uniformMeasure (Fin r.1)).real (EP r.1) =
                  ∫ π, (if π ∈ EP r.1 then (1 : ℝ) else 0)
                    ∂(Equiv.Perm.uniformMeasure (Fin r.1)) := by
                rw [← integral_indicator_one (.of_discrete)]
                refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
                by_cases hπ : π ∈ EP r.1 <;> simp [hπ]
              rw [hi, Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul,
                ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
                one_mul]
            have hER : ∑ π : Equiv.Perm (Fin (m - r.1)),
                  (if π ∈ EP (m - r.1) then (1 : ℝ) else 0) =
                ((m - r.1).factorial : ℝ) *
                  (Equiv.Perm.uniformMeasure (Fin (m - r.1))).real (EP (m - r.1)) := by
              have hi : (Equiv.Perm.uniformMeasure (Fin (m - r.1))).real (EP (m - r.1)) =
                  ∫ π, (if π ∈ EP (m - r.1) then (1 : ℝ) else 0)
                    ∂(Equiv.Perm.uniformMeasure (Fin (m - r.1))) := by
                rw [← integral_indicator_one (.of_discrete)]
                refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
                by_cases hπ : π ∈ EP (m - r.1) <;> simp [hπ]
              rw [hi, Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul,
                ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
                one_mul]
            rw [hEL, hER]
            ring
          have hfib_card : (fib r).card = m.factorial := by
            have hinj : _root_.Set.InjOn (fun _ : Fin (m + 1) ↦ r)
                (({0} : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by simp
            have hc := Equiv.Perm.card_filter_eqOn_finset (α := Fin (m + 1))
              ({0} : Finset (Fin (m + 1))) (fun _ ↦ r) hinj
            simpa [fib] using hc
          have hsum_dbl :
              ((r.1.factorial : ℝ) * ((m - r.1).factorial : ℝ)) * ∑ σ ∈ fib r, indicatorP σ =
                ∑ σ ∈ fib r, ∑ πL : Equiv.Perm (Fin r.1), ∑ πR : Equiv.Perm (Fin (m - r.1)),
                  indicatorP (liftBothPerm r πL πR * σ) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (s := fib r)]
            have hcL : (Fintype.card (Equiv.Perm (Fin r.1)) : ℝ) = r.1.factorial := by
              simp [Fintype.card_perm]
            have hcR : (Fintype.card (Equiv.Perm (Fin (m - r.1))) : ℝ) = (m - r.1).factorial := by
              simp [Fintype.card_perm]
            have hcL' : (Finset.univ : Finset (Equiv.Perm (Fin r.1))).card = r.1.factorial := by
              simp [Fintype.card_perm]
            have hcR' :
                (Finset.univ : Finset (Equiv.Perm (Fin (m - r.1)))).card =
                  (m - r.1).factorial := by
              simp [Fintype.card_perm]
            simp_rw [← hbij_fib, Finset.sum_const, nsmul_eq_mul, hcL', hcR']
            ring
          rw [Finset.sum_congr rfl hpt_avg, Finset.sum_const, hfib_card, nsmul_eq_mul] at hsum_dbl
          have hfac_ne : ((r.1.factorial : ℝ) * ((m - r.1).factorial : ℝ)) ≠ 0 := by positivity
          exact mul_left_cancel₀ hfac_ne (hsum_dbl.trans (by ring))
        simp_rw [hfib_eq, ← Finset.mul_sum]
        rw [← mul_assoc]
        have hfac : (((m + 1).factorial : ℝ)⁻¹) * (m.factorial : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]
        rw [hfac, Fin.sum_univ_eq_sum_range
          (fun r ↦ (Equiv.Perm.uniformMeasure (Fin r)).real (EP r) *
            (Equiv.Perm.uniformMeasure (Fin (m - r))).real (EP (m - r)))]
      rw [hlhs_rec, hrhs_rec]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [EP, ES]
      rw [ih r, ih (m - r)]

/-- Almost surely under `uniformSplitSpaceMeasure`, every coordinate lies in `(0, 1)`. -/
theorem ae_mem_Ioo_uniformSplitSpaceMeasure :
    ∀ᵐ u ∂uniformSplitSpaceMeasure, ∀ v : List Bool, u v ∈ Set.Ioo (0 : ℝ) 1 := by
  have hIoo : uniformSplitUnitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ), 1} := by
      intro x ⟨hx1, hx2⟩
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx1
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases hx1 with h0 | h1
      · left; linarith [hx2.1]
      · right; linarith [hx2.2]
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq, measure_union_null_iff]
    exact ⟨measure_singleton 0, measure_singleton 1⟩
  refine ae_all_iff.mpr fun v ↦ ?_
  have hpull : uniformSplitSpaceMeasure {u | u v ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    have : {u : List Bool → ℝ | u v ∉ Set.Ioo (0 : ℝ) 1} =
        (fun u : List Bool → ℝ ↦ u v) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
    dsimp [uniformSplitSpaceMeasure]
    rw [this, ← Measure.map_apply (measurable_pi_apply v) measurableSet_Ioo.compl,
      Measure.infinitePi_map_eval _ v, hIoo]
  exact ae_iff.mpr hpull

/-- Nonnegativity of `uniformPathWeight` when coordinates lie in `(0, 1)`. -/
theorem uniformPathWeight_nonneg {u : List Bool → ℝ} (hu : ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1)
    (w : List Bool) : 0 ≤ uniformPathWeight u w := by
  induction w generalizing u with
  | nil => simp [uniformPathWeight]
  | cons b w ih =>
    cases b
    · exact mul_nonneg (hu []).1.le (ih fun y ↦ hu (false :: y))
    · exact mul_nonneg (by linarith [(hu []).2]) (ih fun y ↦ hu (true :: y))

/-- Strict positivity of `uniformPathWeight` when coordinates lie in `(0, 1)`. -/
theorem uniformPathWeight_pos {u : List Bool → ℝ} (hu : ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1)
    (w : List Bool) : 0 < uniformPathWeight u w := by
  induction w generalizing u with
  | nil => simp [uniformPathWeight]
  | cons b w ih =>
    cases b
    · exact mul_pos (hu []).1 (ih fun y ↦ hu (false :: y))
    · exact mul_pos (by linarith [(hu []).2]) (ih fun y ↦ hu (true :: y))

/-- Upper bound `uniformPathWeight u w ≤ 1` when coordinates lie in `(0, 1)`. -/
theorem uniformPathWeight_le_one {u : List Bool → ℝ} (hu : ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1)
    (w : List Bool) : uniformPathWeight u w ≤ 1 := by
  induction w generalizing u with
  | nil => simp [uniformPathWeight]
  | cons b w ih =>
    cases b
    · exact (mul_le_of_le_one_right (hu []).1.le (ih fun y ↦ hu (false :: y))).trans (hu []).2.le
    · exact (mul_le_of_le_one_right (by linarith [(hu []).2])
        (ih fun y ↦ hu (true :: y))).trans (by linarith [(hu []).1])

/-- Multiplicativity of `uniformPathWeight` along word concatenation. -/
theorem uniformPathWeight_append {u : List Bool → ℝ} (w z : List Bool) :
    uniformPathWeight u (w ++ z) =
      uniformPathWeight u w * uniformPathWeight (fun y ↦ u (w ++ y)) z := by
  induction w generalizing u with
  | nil => simp [uniformPathWeight]
  | cons b w ih =>
    cases b <;> simp [uniformPathWeight, ih, mul_assoc]

/-- Prefix monotonicity `uniformPathWeight u w ≤ uniformPathWeight u (w.take k)`. -/
theorem uniformPathWeight_take_ge {u : List Bool → ℝ} (hu : ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1)
    (w : List Bool) (k : ℕ) : uniformPathWeight u w ≤ uniformPathWeight u (w.take k) := by
  conv_lhs => rw [← List.take_append_drop k w, uniformPathWeight_append]
  exact mul_le_of_le_one_right (uniformPathWeight_nonneg hu _)
    (uniformPathWeight_le_one (fun y ↦ hu (w.take k ++ y)) _)

/-- Congruence of `uniformPathWeight` under agreement on strict prefixes. -/
theorem uniformPathWeight_congr {u₁ u₂ : List Bool → ℝ} {w : List Bool}
    (h : ∀ v : List Bool, v.length < w.length → u₁ v = u₂ v) :
    uniformPathWeight u₁ w = uniformPathWeight u₂ w := by
  induction w generalizing u₁ u₂ with
  | nil => rfl
  | cons b w ih =>
    have h0 := h [] (by simp)
    cases b <;> simp only [uniformPathWeight, h0] <;> congr 1 <;>
      exact ih fun v hv ↦ h (_ :: v) (by simp [hv])

/-- Deterministic lower bound `m * W(u, w) - |w| ≤ S_m(u, w)` on `(0, 1)^{List Bool}`. -/
theorem uniformSplitCount_ge_sub_length {u : List Bool → ℝ} (hu : ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1)
    (w : List Bool) (m : ℕ) :
    (m : ℝ) * uniformPathWeight u w - (w.length : ℝ) ≤ (uniformSplitCount m u w : ℝ) := by
  induction w generalizing m u with
  | nil => simp [uniformSplitCount, uniformPathWeight]
  | cons b w ih =>
    rcases m with _ | m
    · simp [uniformSplitCount]
      linarith
    · have hx := hu []
      cases b
      · have hih := ih (hu := fun y ↦ hu (false :: y)) (uniformSplitLeft (m + 1) (u []))
        simp only [uniformSplitCount, uniformPathWeight, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hfl : ((m + 1 : ℕ) : ℝ) * u [] - 1 ≤ (uniformSplitLeft (m + 1) (u []) : ℝ) := by
          dsimp [uniformSplitLeft]
          have hlt_m1 : ((m + 1 : ℕ) : ℝ) * u [] < ((m + 1 : ℕ) : ℝ) :=
            mul_lt_of_lt_one_right (by positivity) hx.2
          have hfl_le : ⌊((m + 1 : ℕ) : ℝ) * u []⌋₊ ≤ m := by
            have hlt : ⌊((m + 1 : ℕ) : ℝ) * u []⌋₊ < m + 1 :=
              (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx.1.le)).mpr hlt_m1
            omega
          rw [min_eq_right hfl_le]
          exact (Nat.sub_one_lt_floor _).le
        have hpw_le := uniformPathWeight_le_one (fun y ↦ hu (false :: y)) w
        have hpw_nn := uniformPathWeight_nonneg (fun y ↦ hu (false :: y)) w
        have hmul := mul_le_mul_of_nonneg_right hfl hpw_nn
        push_cast at hmul ⊢
        linarith
      · have hih := ih (hu := fun y ↦ hu (true :: y)) (uniformSplitRight (m + 1) (u []))
        simp only [uniformSplitCount, uniformPathWeight, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hsr : ((m + 1 : ℕ) : ℝ) * (1 - u []) - 1 ≤ (uniformSplitRight (m + 1) (u []) : ℝ) := by
          dsimp [uniformSplitRight, uniformSplitLeft]
          have hle_m : min m ⌊((m + 1 : ℕ) : ℝ) * u []⌋₊ ≤ m := min_le_left _ _
          rw [Nat.cast_sub hle_m]
          have hmin_le : ((min m ⌊((m + 1 : ℕ) : ℝ) * u []⌋₊ : ℕ) : ℝ) ≤
              ((m + 1 : ℕ) : ℝ) * u [] :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans
              (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx.1.le))
          push_cast at hmin_le ⊢
          linarith
        have hpw_le := uniformPathWeight_le_one (fun y ↦ hu (true :: y)) w
        have hpw_nn := uniformPathWeight_nonneg (fun y ↦ hu (true :: y)) w
        have hmul := mul_le_mul_of_nonneg_right hsr hpw_nn
        push_cast at hmul ⊢
        linarith

private lemma map_one_sub_uniformSplitUnitMeasure :
    uniformSplitUnitMeasure.map (fun x : ℝ ↦ 1 - x) = uniformSplitUnitMeasure := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have _ : IsFiniteMeasure (uniformSplitUnitMeasure.map (fun x : ℝ ↦ 1 - x)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  dsimp [uniformSplitUnitMeasure]
  rw [Measure.restrict_apply (hm measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t = Set.Ici (1 - t) := by
    ext x; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
  rw [hpre]
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h1 : Set.Ici (1 - t) ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [mem_inter_iff, mem_Ici, mem_Icc] at hx; linarith
    have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        simp only [mem_inter_iff, mem_Iic, mem_Icc] at hx; linarith
    rw [h1, h2]
  · rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : Set.Ici (1 - t) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 - t) 1 := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
        exact ⟨fun ⟨h, _, h3⟩ ↦ ⟨h, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h, h2, _⟩ ↦ ⟨h2, h⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht1⟩⟩
      rw [h1, h2, Real.volume_Icc, Real.volume_Icc]
      congr 1; ring
    · have h1 : Set.Ici (1 - t) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
        inter_eq_right.mpr fun x hx ↦ by rw [mem_Ici]; linarith [hx.1]
      have h2 : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
        inter_eq_right.mpr fun x hx ↦ hx.2.trans ht1.le
      rw [h1, h2]

/-- Gamma/Poisson tail lower bound `e^{-a} a^{|w|} / |w|! ≤ ℙ(W(u, w) ≥ e^{-a})`. -/
theorem uniformSplitSpaceMeasure_uniformPathWeight_ge (w : List Bool) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) * a ^ w.length / (w.length.factorial : ℝ) ≤
      uniformSplitSpaceMeasure.real {u | Real.exp (-a) ≤ uniformPathWeight u w} := by
  induction w generalizing a with
  | nil =>
    have hset : {u : List Bool → ℝ | Real.exp (-a) ≤ uniformPathWeight u []} = Set.univ := by
      ext u; simp [uniformPathWeight, Real.exp_le_one_iff, ha]
    rw [hset, probReal_univ]
    simp only [List.length_nil, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | cons b v ih =>
    let Φ : (List Bool → ℝ) → ℝ × ((List Bool → ℝ) × (List Bool → ℝ)) :=
      fun u ↦ (u [], (fun y ↦ u (false :: y), fun y ↦ u (true :: y)))
    let g : ℝ → ℝ := if b then (fun x ↦ 1 - x) else id
    have hg_meas : Measurable g := by cases b <;> dsimp [g] <;> fun_prop
    let T : Set (ℝ × (List Bool → ℝ)) :=
      {q | Real.exp (-a) ≤ g q.1 * uniformPathWeight q.2 v}
    have hT_meas : MeasurableSet T :=
      measurableSet_le measurable_const
        ((hg_meas.comp measurable_fst).mul ((measurable_uniformPathWeight v).comp measurable_snd))
    have hprob_eq : uniformSplitSpaceMeasure {u | Real.exp (-a) ≤ uniformPathWeight u (b :: v)} =
        (uniformSplitUnitMeasure.prod uniformSplitSpaceMeasure) T := by
      let π_side : ℝ × ((List Bool → ℝ) × (List Bool → ℝ)) → ℝ × (List Bool → ℝ) :=
        fun q ↦ (q.1, if b then q.2.2 else q.2.1)
      have hside_map : (uniformSplitUnitMeasure.prod
          (uniformSplitSpaceMeasure.prod uniformSplitSpaceMeasure)).map π_side =
          uniformSplitUnitMeasure.prod uniformSplitSpaceMeasure := by
        cases b
        · have heq : π_side = Prod.map id Prod.fst := by ext q <;> simp [π_side]
          rw [heq, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
            Measure.map_fst_prod, measure_univ, one_smul]
        · have heq : π_side = Prod.map id Prod.snd := by ext q <;> simp [π_side]
          rw [heq, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
            Measure.map_snd_prod, measure_univ, one_smul]
      have hπ_meas : Measurable π_side := by cases b <;> dsimp [π_side] <;> fun_prop
      have hΦ_meas : Measurable Φ := by fun_prop
      have hpre : {u | Real.exp (-a) ≤ uniformPathWeight u (b :: v)} = (π_side ∘ Φ) ⁻¹' T := by
        ext u; cases b <;> simp [T, g, π_side, Φ, uniformPathWeight]
      rw [hpre, ← Measure.map_apply (hπ_meas.comp hΦ_meas) hT_meas,
        ← Measure.map_map hπ_meas hΦ_meas,
        map_rootSplit_uniformSplitSpaceMeasure, hside_map]
    have hg_map : uniformSplitUnitMeasure.map g = uniformSplitUnitMeasure := by
      cases b <;> dsimp [g]
      · exact Measure.map_id
      · exact map_one_sub_uniformSplitUnitMeasure
    let T₀ : Set (ℝ × (List Bool → ℝ)) := {q | Real.exp (-a) ≤ q.1 * uniformPathWeight q.2 v}
    have hT₀_meas : MeasurableSet T₀ :=
      measurableSet_le measurable_const
        (measurable_fst.mul ((measurable_uniformPathWeight v).comp measurable_snd))
    have hT_eq : (uniformSplitUnitMeasure.prod uniformSplitSpaceMeasure) T =
        (uniformSplitUnitMeasure.prod uniformSplitSpaceMeasure) T₀ := by
      have : T = (Prod.map g id) ⁻¹' T₀ := rfl
      rw [this, ← Measure.map_apply (hg_meas.prodMap measurable_id) hT₀_meas,
        ← Measure.map_prod_map _ _ hg_meas measurable_id, hg_map, Measure.map_id]
    rw [measureReal_def, hprob_eq, hT_eq, Measure.prod_apply hT₀_meas]
    let ℓ := v.length
    let f_int (x : ℝ) : ℝ :=
      Real.exp (-a) * (x⁻¹ * (a + Real.log x) ^ ℓ / (ℓ.factorial : ℝ))
    have hexp_le1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-a) := Real.exp_pos (-a)
    have h_lower : ∫⁻ x in Set.Ioc (Real.exp (-a)) 1, ENNReal.ofReal (f_int x) ∂volume ≤
        ∫⁻ x, uniformSplitSpaceMeasure (Prod.mk x ⁻¹' T₀) ∂uniformSplitUnitMeasure := by
      have hsub_Icc : Set.Ioc (Real.exp (-a)) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc hexp_pos.le le_rfl)
      have hmono_Ioc : ∫⁻ x in Set.Ioc (Real.exp (-a)) 1, ENNReal.ofReal (f_int x) ∂volume ≤
          ∫⁻ x in Set.Ioc (Real.exp (-a)) 1,
            uniformSplitSpaceMeasure (Prod.mk x ⁻¹' T₀) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
        have hx_pos : 0 < x := hexp_pos.trans hx.1
        have ha' : 0 ≤ a + Real.log x := by
          have := Real.log_lt_log hexp_pos hx.1
          rw [Real.log_exp] at this
          linarith
        have hfib_sub :
            {u' : List Bool → ℝ | Real.exp (-(a + Real.log x)) ≤ uniformPathWeight u' v} ⊆
              Prod.mk x ⁻¹' T₀ := by
          intro u' hu'
          change Real.exp (-(a + Real.log x)) ≤ uniformPathWeight u' v at hu'
          simp only [mem_preimage, T₀, mem_ofPred]
          have hexp_split : Real.exp (-(a + Real.log x)) = Real.exp (-a) / x := by
            rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log x), Real.exp_log hx_pos]
            ring
          rw [hexp_split, div_le_iff₀ hx_pos, mul_comm] at hu'
          exact hu'
        have hih := ih ha'
        have hf_eq : f_int x =
            Real.exp (-(a + Real.log x)) * (a + Real.log x) ^ ℓ / (ℓ.factorial : ℝ) := by
          dsimp [f_int]
          rw [neg_add_rev, Real.exp_add, Real.exp_neg (Real.log x), Real.exp_log hx_pos]
          ring
        rw [hf_eq]
        exact (ENNReal.ofReal_le_ofReal hih).trans
          ((ENNReal.ofReal_toReal (measure_ne_top _ _)).le.trans (measure_mono hfib_sub))
      have hres_eq : ∫⁻ x in Set.Ioc (Real.exp (-a)) 1,
            uniformSplitSpaceMeasure (Prod.mk x ⁻¹' T₀) ∂volume =
          ∫⁻ x in Set.Ioc (Real.exp (-a)) 1,
            uniformSplitSpaceMeasure (Prod.mk x ⁻¹' T₀) ∂uniformSplitUnitMeasure := by
        dsimp [uniformSplitUnitMeasure]
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_Icc]
      exact hmono_Ioc.trans_eq hres_eq |>.trans (setLIntegral_le_lintegral _ _)
    -- Evaluate FTC integral on [exp(-a), 1]
    let F_prim (x : ℝ) : ℝ :=
      Real.exp (-a) * (a + Real.log x) ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)
    have hcont_f : ContinuousOn f_int (Set.uIcc (Real.exp (-a)) 1) := by
      rw [Set.uIcc_of_le hexp_le1]
      refine continuousOn_const.mul ((ContinuousOn.mul
        (continuousOn_id.inv₀ fun x (hx : x ∈ Set.Icc _ _) ↦ (hexp_pos.trans_le hx.1).ne')
        ((continuousOn_const.add (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc _ _) ↦
          (hexp_pos.trans_le hx.1).ne')).pow ℓ)).div_const _)
    have hderiv : ∀ x ∈ Set.uIcc (Real.exp (-a)) 1, HasDerivAt F_prim (f_int x) x := by
      rw [Set.uIcc_of_le hexp_le1]
      intro x hx
      have hx_pos : 0 < x := hexp_pos.trans_le hx.1
      have hd_log : HasDerivAt (fun t : ℝ ↦ a + Real.log t) x⁻¹ x :=
        (Real.hasDerivAt_log hx_pos.ne').const_add a
      have hd_pow := (hasDerivAt_pow (ℓ + 1) (a + Real.log x)).comp x hd_log
      have hd_tot := (hd_pow.const_mul (Real.exp (-a))).div_const ((ℓ + 1).factorial : ℝ)
      refine hd_tot.congr_deriv ?_
      dsimp [f_int]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h1_ne : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc Real.exp (-a) * ((((ℓ + 1 : ℕ) : ℝ) * (a + Real.log x) ^ ℓ) * x⁻¹) /
            (((ℓ + 1 : ℕ) : ℝ) * (ℓ.factorial : ℝ))
          = (((ℓ + 1 : ℕ) : ℝ) * (Real.exp (-a) * (x⁻¹ * (a + Real.log x) ^ ℓ))) /
              (((ℓ + 1 : ℕ) : ℝ) * (ℓ.factorial : ℝ)) := by ring
        _ = Real.exp (-a) * (x⁻¹ * (a + Real.log x) ^ ℓ) / (ℓ.factorial : ℝ) :=
            mul_div_mul_left _ _ h1_ne
        _ = Real.exp (-a) * (x⁻¹ * (a + Real.log x) ^ ℓ / (ℓ.factorial : ℝ)) :=
            mul_div_assoc _ _ _
    have hint_eq : ∫ x in (Real.exp (-a))..1, f_int x =
        Real.exp (-a) * a ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_f.intervalIntegrable)]
      dsimp [F_prim]
      rw [Real.log_one, add_zero, Real.log_exp, add_neg_cancel, zero_pow (by omega),
        mul_zero, zero_div, sub_zero]
    have hf_nn : ∀ x ∈ Set.Ioc (Real.exp (-a)) 1, 0 ≤ f_int x := fun x hx ↦ by
      dsimp [f_int]
      have hx_pos : 0 < x := hexp_pos.trans hx.1
      have ha' : 0 ≤ a + Real.log x := by
        have := Real.log_lt_log hexp_pos hx.1
        rw [Real.log_exp] at this; linarith
      positivity
    have hint_Ioc : IntegrableOn f_int (Set.Ioc (Real.exp (-a)) 1) volume :=
      (hcont_f.mono (by rw [Set.uIcc_of_le hexp_le1])).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hboch : ENNReal.ofReal (∫ x in (Real.exp (-a))..1, f_int x) =
        ∫⁻ x in Set.Ioc (Real.exp (-a)) 1, ENNReal.ofReal (f_int x) ∂volume := by
      rw [intervalIntegral.integral_of_le hexp_le1,
        ← ofReal_integral_eq_lintegral_ofReal hint_Ioc
          ((ae_restrict_mem measurableSet_Ioc).mono hf_nn)]
    rw [hint_eq] at hboch
    have hfin : ∫⁻ x, uniformSplitSpaceMeasure (Prod.mk x ⁻¹' T₀) ∂uniformSplitUnitMeasure ≠ ⊤ := by
      rw [← Measure.prod_apply hT₀_meas]
      exact measure_ne_top _ _
    dsimp [ℓ] at hboch
    simp only [List.length_cons]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr (hboch ▸ h_lower))


end UniformSplitTree

end ProbabilityTheory
