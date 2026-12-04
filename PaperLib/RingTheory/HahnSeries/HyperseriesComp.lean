module

public import PaperLib.RingTheory.HahnSeries.TransseriesHField

import Mathlib.Tactic.Ring
import all PaperLib.RingTheory.HahnSeries.TransseriesTower

/-!
# Right-Composition Shift Automorphisms and Hyperseries Composition Monoids

This module develops right-composition shift automorphisms on the logarithmic-exponential
transseries field $\mathbb{T} = \mathrm{LETransseries}$ and an abstract differential-algebraic
framework for right-composition monoid actions on ordered differential fields:

1. **Right-composition shift automorphisms `upShift` and `downShift` on
   `HahnSeries.LETransseries`**:
   - Lifting `HahnSeries.ExpTransseries.upShift : ExpTransseries →ₐ[ℝ] ExpTransseries` across
     `HahnSeries.leChain` (`NatOrderedFieldChain.constEndo ExpTransseries.upShift
     ExpTransseries.upShift_strictMono`) yields mutually inverse strictly monotone `ℝ`-algebra
     endomorphisms `upShiftAlgHom` ($f \mapsto f \circ \exp(x)$) and `downShiftAlgHom`
     ($f \mapsto f \circ \log(x)$), bundled as `ℝ`-algebra automorphisms
     `HahnSeries.LETransseries.upShift` and `HahnSeries.LETransseries.downShift`.
   - Complete `@[simp, grind =]` API (`upShift_of`, `downShift_of`, `upShift_downShift`,
     `downShift_upShift`, `upShift_symm`, `downShift_symm`, `upShift_strictMono`,
     `downShift_strictMono`, `upShift_lt_upShift_iff`, `downShift_lt_downShift_iff`,
     `upShift_iterLog_succ`, `downShift_iterLog`, `x_lt_upShift_of_gt_real`,
     `downShift_lt_of_gt_real`) together with differential chain rules `deriv_upShift`,
     `deriv_downShift`, `logDeriv_upShift`, and `logDeriv_downShift`.
2. **Hyperseries right-composition monoid (`HahnSeries.Hyperseries.CompMonoid`)**:
   - `HahnSeries.Hyperseries.CompMonoid G K` equips a monoid `G` and a linearly ordered differential
     field `K` with a monoid action `comp : G → (K →+*o K)` by order-preserving ring endomorphisms
     and a distinguished identity coordinate `idElem : K` satisfying `comp_one`, `comp_mul`, and
     the chain rule `(comp g f)′ = (comp g idElem)′ * comp g (f′)`.
   - Algebraic, order, logarithmic-derivative, constant-subfield invariance
     (`mem_constantSubfield_comp`), and asymptotic dominance invariance (`asympDom_comp_iff`,
     `asympStrictDom_comp_iff`) APIs on `Differential.convexValuationSubring K`.
3. **Integer-iterate shift action and witness on $\mathbb{T}$**:
   - `HahnSeries.LETransseries.zpowShift (z : ℤ) : LETransseries ≃ₐ[ℝ] LETransseries`,
     instantiating `HahnSeries.LETransseries.compMonoid : Hyperseries.CompMonoid (Multiplicative ℤ)
     LETransseries` with `idElem := LETransseries.x`, and the unconditional `0`-axiom witness
     `HahnSeries.LETransseries.exists_hyperseries_comp_witness`.

## Main declarations

* `HahnSeries.LETransseries.upShiftAlgHom`, `HahnSeries.LETransseries.downShiftAlgHom`,
  `HahnSeries.LETransseries.upShift`, `HahnSeries.LETransseries.downShift`
* `HahnSeries.LETransseries.deriv_upShift`, `HahnSeries.LETransseries.deriv_downShift`,
  `HahnSeries.LETransseries.logDeriv_upShift`, `HahnSeries.LETransseries.logDeriv_downShift`
* `HahnSeries.Hyperseries.CompMonoid`, `HahnSeries.Hyperseries.CompMonoid.comp_logDeriv`,
  `HahnSeries.Hyperseries.CompMonoid.mem_constantSubfield_comp`,
  `HahnSeries.Hyperseries.CompMonoid.asympDom_comp_iff`,
  `HahnSeries.Hyperseries.CompMonoid.asympStrictDom_comp_iff`
* `HahnSeries.LETransseries.zpowShift`, `HahnSeries.LETransseries.compMonoid`,
  `HahnSeries.LETransseries.exists_hyperseries_comp_witness`
-/

public section

open scoped Differential

namespace HahnSeries

/-! ### 1. Right-composition shift automorphisms `upShift` and `downShift` on `LETransseries` -/

namespace LETransseries

private lemma upShiftFun_wellDef_aux {a b : ℕ} (hab : a ≤ b) (f : ExpTransseries) :
    leChain.transStep hab (ExpTransseries.upShift f) =
      ExpTransseries.upShift (leChain.transStep hab f) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; simp
    · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
      rw [leChain.transStep_of_le_succ hak' hab, leChain.transStep_of_le_succ hak' hab, ih hak']
      have hstep : leChain.step k = ExpTransseries.upShift :=
        NatOrderedFieldChain.constEndo_step (R := ℝ) ExpTransseries.upShift
          ExpTransseries.upShift_strictMono k
      rw [hstep]

private noncomputable def upShiftFun (t : LETransseries) : LETransseries :=
  let k := (leChain.exists_of t).choose
  let fk := (leChain.exists_of t).choose_spec.choose
  leChain.of k (ExpTransseries.upShift fk)

private lemma upShiftFun_of (m : ℕ) (g : ExpTransseries) :
    upShiftFun (leChain.of m g) = leChain.of m (ExpTransseries.upShift g) := by
  let t := leChain.of m g
  let n := (leChain.exists_of t).choose
  let fn := (leChain.exists_of t).choose_spec.choose
  have ht : leChain.of m g = leChain.of n fn := (leChain.exists_of t).choose_spec.choose_spec
  change leChain.of n (ExpTransseries.upShift fn) = leChain.of m (ExpTransseries.upShift g)
  let N := max m n
  have hm : m ≤ N := le_max_left m n
  have hn : n ≤ N := le_max_right m n
  have hstep_eq : leChain.transStep hm g = leChain.transStep hn fn :=
    (leChain.of_strictMono N).injective <| by
      rw [leChain.of_transStep, leChain.of_transStep, ht]
  have hup_eq : leChain.transStep hn (ExpTransseries.upShift fn) =
      leChain.transStep hm (ExpTransseries.upShift g) := by
    rw [upShiftFun_wellDef_aux hn, upShiftFun_wellDef_aux hm, hstep_eq]
  rw [← leChain.of_transStep hn, hup_eq, leChain.of_transStep hm]

/-- Upward right-composition `ℝ`-algebra endomorphism `f ↦ f ∘ exp(x)` on `LETransseries`,
defined stagewise by `leChain.of k fk ↦ leChain.of k (ExpTransseries.upShift fk)`. -/
noncomputable def upShiftAlgHom : LETransseries →ₐ[ℝ] LETransseries where
  toFun := upShiftFun
  map_one' := by
    conv_lhs => rw [← map_one (leChain.of 0)]
    rw [upShiftFun_of, map_one, map_one]
  map_mul' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := leChain.exists_of₂ a b
    rw [← map_mul, upShiftFun_of, map_mul, map_mul, upShiftFun_of, upShiftFun_of]
  map_zero' := by
    conv_lhs => rw [← map_zero (leChain.of 0)]
    rw [upShiftFun_of, map_zero, map_zero]
  map_add' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := leChain.exists_of₂ a b
    rw [← map_add, upShiftFun_of, map_add, map_add, upShiftFun_of, upShiftFun_of]
  commutes' r := by
    conv_lhs => rw [← AlgHom.commutes (leChain.of 0) r]
    rw [upShiftFun_of, AlgHom.commutes, AlgHom.commutes]

private lemma downShiftFun_wellDef_aux {a b : ℕ} (hab : a ≤ b) (f : ExpTransseries) :
    leChain.of (b + 1) (leChain.transStep hab f) = leChain.of (a + 1) f := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; simp
    · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
      rw [leChain.transStep_of_le_succ hak' hab]
      have hstep : leChain.step (k + 1) (leChain.transStep hak' f) =
          leChain.step k (leChain.transStep hak' f) := by
        rw [NatOrderedFieldChain.constEndo_step, NatOrderedFieldChain.constEndo_step]
      have hof : leChain.of (k + 2) (leChain.step (k + 1) (leChain.transStep hak' f)) =
          leChain.of (k + 1) (leChain.transStep hak' f) :=
        leChain.of_step (k + 1) (leChain.transStep hak' f)
      rw [← hstep, hof, ih hak']

private noncomputable def downShiftFun (t : LETransseries) : LETransseries :=
  let k := (leChain.exists_of t).choose
  let fk := (leChain.exists_of t).choose_spec.choose
  leChain.of (k + 1) fk

private lemma downShiftFun_of (m : ℕ) (g : ExpTransseries) :
    downShiftFun (leChain.of m g) = leChain.of (m + 1) g := by
  let t := leChain.of m g
  let n := (leChain.exists_of t).choose
  let fn := (leChain.exists_of t).choose_spec.choose
  have ht : leChain.of m g = leChain.of n fn := (leChain.exists_of t).choose_spec.choose_spec
  change leChain.of (n + 1) fn = leChain.of (m + 1) g
  let N := max m n
  have hm : m ≤ N := le_max_left m n
  have hn : n ≤ N := le_max_right m n
  have hstep_eq : leChain.transStep hm g = leChain.transStep hn fn :=
    (leChain.of_strictMono N).injective <| by
      rw [leChain.of_transStep, leChain.of_transStep, ht]
  rw [← downShiftFun_wellDef_aux hn fn, ← hstep_eq, downShiftFun_wellDef_aux hm g]

/-- Downward right-composition `ℝ`-algebra endomorphism `f ↦ f ∘ log(x)` on `LETransseries`,
defined stagewise by `leChain.of k fk ↦ leChain.of (k + 1) fk`. -/
noncomputable def downShiftAlgHom : LETransseries →ₐ[ℝ] LETransseries where
  toFun := downShiftFun
  map_one' := by
    conv_lhs => rw [← map_one (leChain.of 0)]
    rw [downShiftFun_of, map_one]
  map_mul' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := leChain.exists_of₂ a b
    rw [← map_mul, downShiftFun_of, map_mul, downShiftFun_of, downShiftFun_of]
  map_zero' := by
    conv_lhs => rw [← map_zero (leChain.of 0)]
    rw [downShiftFun_of, map_zero]
  map_add' a b := by
    obtain ⟨N, u, v, rfl, rfl⟩ := leChain.exists_of₂ a b
    rw [← map_add, downShiftFun_of, map_add, downShiftFun_of, downShiftFun_of]
  commutes' r := by
    conv_lhs => rw [← AlgHom.commutes (leChain.of 0) r]
    rw [downShiftFun_of, AlgHom.commutes]

private lemma upShiftAlgHom_of (k : ℕ) (fk : ExpTransseries) :
    upShiftAlgHom (leChain.of k fk) = leChain.of k (ExpTransseries.upShift fk) :=
  upShiftFun_of k fk

private lemma downShiftAlgHom_of (k : ℕ) (fk : ExpTransseries) :
    downShiftAlgHom (leChain.of k fk) = leChain.of (k + 1) fk :=
  downShiftFun_of k fk

private lemma upShiftAlgHom_downShiftAlgHom (t : LETransseries) :
    upShiftAlgHom (downShiftAlgHom t) = t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  rw [downShiftAlgHom_of, upShiftAlgHom_of]
  simpa only [NatOrderedFieldChain.constEndo_step] using leChain.of_step k fk

private lemma downShiftAlgHom_upShiftAlgHom (t : LETransseries) :
    downShiftAlgHom (upShiftAlgHom t) = t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  rw [upShiftAlgHom_of, downShiftAlgHom_of]
  simpa only [NatOrderedFieldChain.constEndo_step] using leChain.of_step k fk

/-- Upward right-composition `ℝ`-algebra automorphism `f ↦ f ∘ exp(x)` on `LETransseries`. -/
noncomputable def upShift : LETransseries ≃ₐ[ℝ] LETransseries :=
  { upShiftAlgHom with
    invFun := downShiftAlgHom
    left_inv := downShiftAlgHom_upShiftAlgHom
    right_inv := upShiftAlgHom_downShiftAlgHom }

/-- Downward right-composition `ℝ`-algebra automorphism `f ↦ f ∘ log(x)` on `LETransseries`. -/
noncomputable def downShift : LETransseries ≃ₐ[ℝ] LETransseries :=
  upShift.symm

@[simp, grind =]
theorem upShift_of (k : ℕ) (fk : ExpTransseries) :
    upShift (leChain.of k fk) = leChain.of k (ExpTransseries.upShift fk) :=
  upShiftFun_of k fk

@[simp, grind =]
theorem downShift_of (k : ℕ) (fk : ExpTransseries) :
    downShift (leChain.of k fk) = leChain.of (k + 1) fk :=
  downShiftFun_of k fk

@[simp, grind =]
theorem upShiftAlgHom_apply (t : LETransseries) : upShiftAlgHom t = upShift t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  rw [upShiftAlgHom_of, upShift_of]

@[simp, grind =]
theorem downShiftAlgHom_apply (t : LETransseries) : downShiftAlgHom t = downShift t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  rw [downShiftAlgHom_of, downShift_of]

@[simp, grind =]
theorem upShift_downShift (t : LETransseries) : upShift (downShift t) = t :=
  upShift.apply_symm_apply t

@[simp, grind =]
theorem downShift_upShift (t : LETransseries) : downShift (upShift t) = t :=
  upShift.symm_apply_apply t

@[simp, grind =]
theorem upShift_symm : upShift.symm = downShift :=
  AlgEquiv.ext fun t ↦ upShift.symm_apply_eq.mpr (upShift_downShift t).symm

@[simp, grind =]
theorem downShift_symm : downShift.symm = upShift :=
  AlgEquiv.ext fun t ↦ downShift.symm_apply_eq.mpr (downShift_upShift t).symm

/-- `LETransseries.upShift` is strictly order-preserving. -/
theorem upShift_strictMono : StrictMono upShift := fun a b hab ↦ by
  obtain ⟨N, fa, fb, rfl, rfl⟩ := leChain.exists_of₂ a b
  rw [upShift_of, upShift_of]
  exact leChain.of_strictMono N
    (ExpTransseries.upShift_strictMono ((leChain.of_strictMono N).lt_iff_lt.mp hab))

/-- `LETransseries.downShift` is strictly order-preserving. -/
theorem downShift_strictMono : StrictMono downShift := fun a b hab ↦ by
  obtain ⟨N, fa, fb, rfl, rfl⟩ := leChain.exists_of₂ a b
  rw [downShift_of, downShift_of]
  exact leChain.of_strictMono (N + 1) ((leChain.of_strictMono N).lt_iff_lt.mp hab)

@[simp, grind =]
theorem upShift_lt_upShift_iff {a b : LETransseries} : upShift a < upShift b ↔ a < b :=
  upShift_strictMono.lt_iff_lt

@[simp, grind =]
theorem downShift_lt_downShift_iff {a b : LETransseries} : downShift a < downShift b ↔ a < b :=
  downShift_strictMono.lt_iff_lt

@[simp, grind =]
theorem upShift_le_upShift_iff {a b : LETransseries} : upShift a ≤ upShift b ↔ a ≤ b :=
  upShift_strictMono.le_iff_le

@[simp, grind =]
theorem downShift_le_downShift_iff {a b : LETransseries} : downShift a ≤ downShift b ↔ a ≤ b :=
  downShift_strictMono.le_iff_le

private lemma iterLog_eq_of (k : ℕ) : iterLog k = leChain.of k ExpTransseries.x := rfl

private lemma x_eq_of_zero : x = leChain.of 0 ExpTransseries.x := rfl

/-- Upward shift lowers the iterated-logarithm index: `upShift (iterLog (k + 1)) = iterLog k`. -/
@[simp, grind =]
theorem upShift_iterLog_succ (k : ℕ) : upShift (iterLog (k + 1)) = iterLog k := by
  rw [iterLog_eq_of, upShift_of, iterLog_eq_of]
  simpa only [NatOrderedFieldChain.constEndo_step] using leChain.of_step k ExpTransseries.x

/-- Downward shift raises the iterated-logarithm index: `downShift (iterLog k) = iterLog (k + 1)`.
-/
@[simp, grind =]
theorem downShift_iterLog (k : ℕ) : downShift (iterLog k) = iterLog (k + 1) := by
  rw [iterLog_eq_of, downShift_of, iterLog_eq_of]

/-- For every infinite element `leChain.of 0 f > ℝ` in stage `0`, `x < upShift (leChain.of 0 f)`. -/
theorem x_lt_upShift_of_gt_real {f : ExpTransseries}
    (hf : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < f) :
    x < upShift (leChain.of 0 f) := by
  rw [x_eq_of_zero, upShift_of]
  exact leChain.of_strictMono 0 (ExpTransseries.x_lt_upShift_of_gt_real hf)

private lemma expStageInrHom_fst_eq (n : ℕ) (g : ExpStageGamma n) :
    ((expStageInrHom n g : LexAddPair (ExpStageDelta n) (ExpStageGamma n))).fst = 0 := by
  change (LexAddPair.inrOrderAddMonoidHom g :
    LexAddPair (ExpStageDelta n) (ExpStageGamma n)).fst = 0
  rw [LexAddPair.coe_inrOrderAddMonoidHom]
  exact LexAddPair.fst_inr g

private lemma expStageInrHom_snd_eq (n : ℕ) (g : ExpStageGamma n) :
    ((expStageInrHom n g : LexAddPair (ExpStageDelta n) (ExpStageGamma n))).snd = g := by
  change (LexAddPair.inrOrderAddMonoidHom g :
    LexAddPair (ExpStageDelta n) (ExpStageGamma n)).snd = g
  rw [LexAddPair.coe_inrOrderAddMonoidHom]
  exact LexAddPair.snd_inr g

private lemma stageShift_lt_inr :
    ∀ (n : ℕ) {g : ExpStageGamma n}, g < 0 →
      (ExpTransseries.stageShiftPack n).hom g < expStageInrHom n g
  | 0, g, hg => by
    have hnew : ((ExpTransseries.stageShiftPack 0).hom g :
        LexAddPair (ExpStageDelta 0) BaseRealGroup).fst < 0 :=
      (ExpTransseries.stageShiftPack 0).maps_new hg
    exact LexAddPair.lt_iff.mpr (Or.inl (by rwa [expStageInrHom_fst_eq 0 g]))
  | m + 1, p, hp => by
    let p' : LexAddPair (ExpStageDelta m) (ExpStageGamma m) := p
    rcases LexAddPair.lt_iff.mp (show p' < 0 from hp) with hfst | ⟨hfst0, hsnd⟩
    · have hnew : ((ExpTransseries.stageShiftPack (m + 1)).hom p :
          LexAddPair (ExpStageDelta (m + 1)) (ExpStageGamma (m + 1))).fst < 0 :=
        (ExpTransseries.stageShiftPack (m + 1)).maps_new hfst
      exact LexAddPair.lt_iff.mpr (Or.inl (by rwa [expStageInrHom_fst_eq (m + 1) p]))
    · have hp_eq : p = expStageInrHom m p'.snd := by
        change p' = (expStageInrHom m p'.snd : LexAddPair (ExpStageDelta m) (ExpStageGamma m))
        ext1
        · rw [hfst0, expStageInrHom_fst_eq]; rfl
        · exact (expStageInrHom_snd_eq m p'.snd).symm
      rw [hp_eq, ExpTransseries.stageShift_inr]
      change ((expStageInrHom (m + 1) ((ExpTransseries.stageShiftPack m).hom p'.snd) :
          LexAddPair (ExpStageDelta (m + 1)) (ExpStageGamma (m + 1)))) <
        (expStageInrHom (m + 1) (expStageInrHom m p'.snd) :
          LexAddPair (ExpStageDelta (m + 1)) (ExpStageGamma (m + 1)))
      refine LexAddPair.lt_iff.mpr (Or.inr ⟨?_, ?_⟩)
      · rw [expStageInrHom_fst_eq, expStageInrHom_fst_eq]
      · rw [expStageInrHom_snd_eq, expStageInrHom_snd_eq]
        exact stageShift_lt_inr m hsnd

private lemma expTransseries_id_lt_upShift {f : ExpTransseries}
    (hf : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < f) :
    f < ExpTransseries.upShift f := by
  obtain ⟨n, fn, rfl⟩ := expChain.exists_of f
  have hfn_gt : ∀ c : ℝ, algebraMap ℝ (LexHahnSeries (ExpStageGamma n) ℝ) c < fn := fun c ↦
    (expChain.of_strictMono n).lt_iff_lt.mp (by simpa [AlgHom.commutes] using hf c)
  obtain ⟨hpos, hord⟩ := LexHahnSeries.gt_all_real_iff.mp hfn_gt
  have hfns : fn.toSeries ≠ 0 := fun h0 ↦ ne_of_gt hpos (by ext1; exact h0)
  have hord_lt_zero : fn.toSeries.order < 0 := by
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hfns, WithTop.coe_lt_zero] at hord
  have hup_pos : 0 < ExpTransseries.stageUpAlgHom n fn := by
    simpa using ExpTransseries.stageUpAlgHom_strictMono n hpos
  have hstep_pos : 0 < expChain.step n fn := by
    simpa using expChain.step_strictMono n hpos
  have hup_ord : (ExpTransseries.stageUpAlgHom n fn).toSeries.orderTop =
      WithTop.some ((ExpTransseries.stageShiftPack n).hom fn.toSeries.order) := by
    rw [ExpTransseries.stageUpAlgHom, LexHahnSeries.toSeries_embDomainAlgHom]
    refine HahnSeries.orderTop_eq_of_le ?_ fun q hq ↦ ?_
    · rw [HahnSeries.support_embDomain]
      exact ⟨fn.toSeries.order, HahnSeries.coeff_order_eq_zero.not.mpr hfns,
        by simp [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]⟩
    · rw [HahnSeries.support_embDomain] at hq
      rcases hq with ⟨a, ha, rfl⟩
      rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
      have hle : fn.toSeries.order ≤ a := by
        rw [← WithTop.coe_le_coe, HahnSeries.order_eq_orderTop_of_ne_zero hfns]
        exact HahnSeries.orderTop_le_of_coeff_ne_zero ha
      exact OrderHomClass.mono (ExpTransseries.stageShiftPack n).hom hle
  have hinr_inj : Function.Injective (expStageInrHom n) := fun a b hab ↦ by
    have h := congrArg (fun p : LexAddPair (ExpStageDelta n) (ExpStageGamma n) ↦ p.snd) hab
    rwa [expStageInrHom_snd_eq, expStageInrHom_snd_eq] at h
  have hstep_ord : (expChain.step n fn).toSeries.orderTop =
      WithTop.some (expStageInrHom n fn.toSeries.order) := by
    change (LexHahnSeries.embDomainAlgHom (R := ℝ) (expStageInrHom n)
      hinr_inj fn).toSeries.orderTop = _
    rw [LexHahnSeries.toSeries_embDomainAlgHom]
    refine HahnSeries.orderTop_eq_of_le ?_ fun q hq ↦ ?_
    · rw [HahnSeries.support_embDomain]
      exact ⟨fn.toSeries.order, HahnSeries.coeff_order_eq_zero.not.mpr hfns,
        by simp [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]⟩
    · rw [HahnSeries.support_embDomain] at hq
      rcases hq with ⟨a, ha, rfl⟩
      rw [coe_orderEmbeddingOfInjectiveOrderAddMonoidHom]
      have hle : fn.toSeries.order ≤ a := by
        rw [← WithTop.coe_le_coe, HahnSeries.order_eq_orderTop_of_ne_zero hfns]
        exact HahnSeries.orderTop_le_of_coeff_ne_zero ha
      exact OrderHomClass.mono (expStageInrHom n) hle
  have hord_cmp : (ExpTransseries.stageUpAlgHom n fn).toSeries.orderTop <
      (expChain.step n fn).toSeries.orderTop := by
    rw [hup_ord, hstep_ord, WithTop.coe_lt_coe]
    exact stageShift_lt_inr n hord_lt_zero
  have habs :
      |(toLex (expChain.step n fn).toSeries :
          Lex (ℝ⟦(ExpStageGamma (n + 1))⟧))| <
        |toLex (ExpTransseries.stageUpAlgHom n fn).toSeries| :=
    HahnSeries.abs_lt_abs_of_orderTop_ofLex hord_cmp
  rw [abs_of_pos (LexHahnSeries.lt_iff_toLex.mp hstep_pos),
    abs_of_pos (LexHahnSeries.lt_iff_toLex.mp hup_pos)] at habs
  have hlt_stage : expChain.of (n + 1) (expChain.step n fn) <
      expChain.of (n + 1) (ExpTransseries.stageUpAlgHom n fn) :=
    expChain.of_strictMono (n + 1) (LexHahnSeries.lt_iff_toLex.mpr habs)
  rwa [expChain.of_step n fn, ← ExpTransseries.upShift_of n fn] at hlt_stage

/-- For every infinite element `t > ℝ` in `LETransseries`, `t < upShift t`. -/
theorem lt_upShift_of_gt_real {t : LETransseries}
    (ht : ∀ c : ℝ, algebraMap ℝ LETransseries c < t) :
    t < upShift t := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  have hfk_gt : ∀ c : ℝ, algebraMap ℝ ExpTransseries c < fk := fun c ↦
    (leChain.of_strictMono k).lt_iff_lt.mp (by simpa [AlgHom.commutes] using ht c)
  rw [upShift_of]
  exact leChain.of_strictMono k (expTransseries_id_lt_upShift hfk_gt)

/-- For every infinite element `t > ℝ` in `LETransseries`, `downShift t < t`. -/
theorem downShift_lt_of_gt_real {t : LETransseries}
    (ht : ∀ c : ℝ, algebraMap ℝ LETransseries c < t) :
    downShift t < t := by
  have hgt : ∀ c : ℝ, algebraMap ℝ LETransseries c < downShift t := fun c ↦ by
    have hlt := ht c
    rw [← AlgEquiv.commutes downShift c]
    exact downShift_strictMono hlt
  simpa only [upShift_downShift] using lt_upShift_of_gt_real hgt

private lemma deriv_of_eq (k : ℕ) (fk : ExpTransseries) :
    deriv (leChain.of k fk) =
      (∏ m ∈ Finset.range k, iterLog m)⁻¹ * leChain.of k (ExpTransseries.deriv fk) := by
  have h1 : deriv = NatOrderedFieldChain.liftTwistedDerivation ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.deriv ExpTransseries.x_pos
      ExpTransseries.deriv_upShift := rfl
  have h2 : (NatOrderedFieldChain.chainPrefixProd ExpTransseries.upShift
      ExpTransseries.upShift_strictMono ExpTransseries.x k : LETransseries) =
      ∏ m ∈ Finset.range k, iterLog m := by
    induction k with
    | zero =>
      rw [NatOrderedFieldChain.chainPrefixProd_zero, Finset.prod_range_zero]
    | succ m ih =>
      rw [NatOrderedFieldChain.chainPrefixProd_succ, Finset.prod_range_succ, ih]
      rfl
  rw [h1, ← h2]
  exact NatOrderedFieldChain.liftTwistedDerivation_of _ _ _ _ _ k fk

/-- Differential chain rule for `upShift` in `LETransseries`:
`deriv (upShift t) = upShift x * upShift (deriv t)`. -/
theorem deriv_upShift (t : LETransseries) :
    deriv (upShift t) = upShift x * upShift (deriv t) := by
  obtain ⟨k, fk, rfl⟩ := leChain.exists_of t
  cases k with
  | zero =>
    rw [upShift_of, deriv_of_eq, Finset.prod_range_zero, inv_one, one_mul,
      ExpTransseries.deriv_upShift, map_mul, ← upShift_of 0 ExpTransseries.x, ← x_eq_of_zero,
      deriv_of_eq, Finset.prod_range_zero, inv_one, one_mul, upShift_of]
  | succ m =>
    have hup_succ : upShift (leChain.of (m + 1) fk) = leChain.of m fk := by
      rw [upShift_of]
      simpa only [NatOrderedFieldChain.constEndo_step] using leChain.of_step m fk
    have hx_ne : upShift x ≠ 0 := by
      rw [← map_zero upShift]
      exact (upShift_strictMono x_pos).ne'
    rw [hup_succ, deriv_of_eq m fk, deriv_of_eq (m + 1) fk, Finset.prod_range_succ', iterLog_zero]
    rw [map_mul upShift _ (leChain.of (m + 1) (ExpTransseries.deriv fk))]
    rw [map_inv₀ upShift ((∏ k ∈ Finset.range m, iterLog (k + 1)) * x)]
    rw [map_mul upShift (∏ k ∈ Finset.range m, iterLog (k + 1)) x]
    have hprod_up : upShift (∏ i ∈ Finset.range m, iterLog (i + 1)) =
        ∏ i ∈ Finset.range m, iterLog i := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ upShift_iterLog_succ i
    have hder_up : upShift (leChain.of (m + 1) (ExpTransseries.deriv fk)) =
        leChain.of m (ExpTransseries.deriv fk) := by
      rw [upShift_of]
      simpa only [NatOrderedFieldChain.constEndo_step] using
        leChain.of_step m (ExpTransseries.deriv fk)
    rw [hprod_up, hder_up, mul_inv]
    ring_nf
    rw [mul_assoc _ (upShift x) (upShift x)⁻¹, mul_inv_cancel₀ hx_ne, mul_one]

/-- Differential chain rule for `downShift` in `LETransseries`:
`deriv (downShift t) = x⁻¹ * downShift (deriv t)`. -/
theorem deriv_downShift (t : LETransseries) :
    deriv (downShift t) = x⁻¹ * downShift (deriv t) := by
  have hx_ne : x ≠ 0 := x_pos.ne'
  have h := congrArg downShift (deriv_upShift (downShift t))
  rw [upShift_downShift, map_mul, downShift_upShift, downShift_upShift] at h
  have hmul := congrArg (fun u ↦ x⁻¹ * u) h
  rw [← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul] at hmul
  exact hmul.symm

/-- Logarithmic-derivative chain rule for `upShift` in `LETransseries`:
`deriv (upShift t) / upShift t = upShift x * upShift (deriv t / t)`. -/
theorem logDeriv_upShift (t : LETransseries) :
    deriv (upShift t) / upShift t = upShift x * upShift (deriv t / t) := by
  rw [deriv_upShift, map_div₀]
  ring

/-- Logarithmic-derivative chain rule for `downShift` in `LETransseries`:
`deriv (downShift t) / downShift t = x⁻¹ * downShift (deriv t / t)`. -/
theorem logDeriv_downShift (t : LETransseries) :
    deriv (downShift t) / downShift t = x⁻¹ * downShift (deriv t / t) := by
  rw [deriv_downShift, map_div₀]
  ring

end LETransseries

/-! ### 2. Hyperseries right-composition monoid (`HahnSeries.Hyperseries.CompMonoid`) -/

namespace Hyperseries

/-- A right-composition monoid action of a monoid `G` by order-preserving ring endomorphisms
on a linearly ordered differential field `K`, equipped with a distinguished identity coordinate
`idElem : K` satisfying the differential chain rule `(comp g f)′ = (comp g idElem)′ * comp g (f′)`.
-/
@[ext]
structure CompMonoid (G K : Type*) [Monoid G] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Differential K] where
  /-- Right-composition action `g ↦ (f ↦ f ∘ φ_g)` by order-preserving ring endomorphisms. -/
  comp : G → (K →+*o K)
  /-- Distinguished identity coordinate `x ∈ K`. -/
  idElem : K
  /-- Identity element of `G` acts as the identity map on `K`. -/
  comp_one : ∀ f : K, comp 1 f = f
  /-- Monoid multiplication corresponds to composition of right-composition actions:
  `(f ∘ φ_h) ∘ φ_g = f ∘ φ_{gh}`. -/
  comp_mul : ∀ (g h : G) (f : K), comp (g * h) f = comp g (comp h f)
  /-- Differential chain rule `(f ∘ φ_g)′ = φ_g′ * (f′ ∘ φ_g)` where `φ_g = comp g idElem`. -/
  comp_deriv : ∀ (g : G) (f : K), (comp g f)′ = (comp g idElem)′ * comp g (f′)

namespace CompMonoid

section MonoidAction

variable {G K : Type*} [Monoid G] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [Differential K] (M : CompMonoid G K)

@[simp, grind =]
theorem comp_one_apply (f : K) : M.comp 1 f = f :=
  M.comp_one f

@[simp, grind =]
theorem comp_mul_apply (g h : G) (f : K) : M.comp (g * h) f = M.comp g (M.comp h f) :=
  M.comp_mul g h f

@[simp, grind =]
theorem comp_add (g : G) (a b : K) : M.comp g (a + b) = M.comp g a + M.comp g b :=
  map_add (M.comp g) a b

@[simp, grind =]
theorem comp_sub (g : G) (a b : K) : M.comp g (a - b) = M.comp g a - M.comp g b :=
  map_sub (M.comp g) a b

@[simp, grind =]
theorem comp_neg (g : G) (a : K) : M.comp g (-a) = -M.comp g a :=
  map_neg (M.comp g) a

@[simp, grind =]
theorem comp_zero (g : G) : M.comp g 0 = 0 :=
  map_zero (M.comp g)

@[simp, grind =]
theorem comp_one_ring (g : G) : M.comp g 1 = 1 :=
  map_one (M.comp g)

@[simp, grind =]
theorem comp_mul_ring (g : G) (a b : K) : M.comp g (a * b) = M.comp g a * M.comp g b :=
  map_mul (M.comp g) a b

@[grind =]
theorem comp_inv (g : G) (a : K) : M.comp g a⁻¹ = (M.comp g a)⁻¹ :=
  map_inv₀ (M.comp g) a

@[grind =]
theorem comp_div (g : G) (a b : K) : M.comp g (a / b) = M.comp g a / M.comp g b :=
  map_div₀ (M.comp g) a b

@[simp, grind =]
theorem comp_pow (g : G) (a : K) (n : ℕ) : M.comp g (a ^ n) = M.comp g a ^ n :=
  map_pow (M.comp g) a n

@[grind =]
theorem comp_zpow (g : G) (a : K) (z : ℤ) : M.comp g (a ^ z) = M.comp g a ^ z :=
  map_zpow₀ (M.comp g) a z

@[grind =]
theorem comp_abs (g : G) (a : K) : M.comp g |a| = |M.comp g a| :=
  map_abs (M.comp g) a

/-- Each right-composition endomorphism `M.comp g` is injective. -/
theorem comp_injective (g : G) : Function.Injective (M.comp g) :=
  (M.comp g).toRingHom.injective

/-- Each right-composition endomorphism `M.comp g` is strictly order-preserving. -/
theorem comp_strictMono (g : G) : StrictMono (M.comp g) :=
  (OrderHomClass.mono (M.comp g)).strictMono_of_injective (M.comp_injective g)

@[simp, grind =]
theorem comp_lt_iff (g : G) {a b : K} : M.comp g a < M.comp g b ↔ a < b :=
  (M.comp_strictMono g).lt_iff_lt

@[simp, grind =]
theorem comp_le_iff (g : G) {a b : K} : M.comp g a ≤ M.comp g b ↔ a ≤ b :=
  (M.comp_strictMono g).le_iff_le

@[simp, grind =]
theorem comp_eq_iff (g : G) {a b : K} : M.comp g a = M.comp g b ↔ a = b :=
  (M.comp_injective g).eq_iff

@[grind =]
theorem comp_eq_zero_iff (g : G) {a : K} : M.comp g a = 0 ↔ a = 0 :=
  map_eq_zero_iff (M.comp g) (M.comp_injective g)

@[simp, grind =]
theorem comp_eq_one_iff (g : G) {a : K} : M.comp g a = 1 ↔ a = 1 :=
  map_eq_one_iff (M.comp g) (M.comp_injective g)

/-- Logarithmic-derivative chain rule in a `CompMonoid`:
`(comp g f)′ / comp g f = (comp g idElem)′ * comp g (f′ / f)`. -/
@[simp, grind =]
theorem comp_logDeriv (g : G) (f : K) :
    (M.comp g f)′ / M.comp g f = (M.comp g M.idElem)′ * M.comp g (f′ / f) := by
  rw [M.comp_deriv, M.comp_div]
  ring

/-- Right-composition preserves differential constants: if `c ∈ constantSubfield K`, then
`M.comp g c ∈ constantSubfield K`. -/
theorem mem_constantSubfield_comp (g : G) {c : K} (hc : c ∈ Differential.constantSubfield K) :
    M.comp g c ∈ Differential.constantSubfield K := by
  rw [Differential.mem_constantSubfield_iff] at hc ⊢
  rw [M.comp_deriv, hc, M.comp_zero, mul_zero]

/-- Right-composition preserves asymptotic dominance `AsympDom` on `convexValuationSubring K`. -/
theorem asympDom_comp (g : G) {f h : K}
    (hfh : (Differential.convexValuationSubring K).AsympDom f h) :
    (Differential.convexValuationSubring K).AsympDom (M.comp g f) (M.comp g h) := by
  by_cases hh : h = 0
  · subst hh
    rw [ValuationSubring.asympDom_zero_right_iff] at hfh
    subst hfh
    rw [M.comp_zero]
    exact (Differential.convexValuationSubring K).asympDom_refl 0
  · have hgh : M.comp g h ≠ 0 := (M.comp_eq_zero_iff g).not.mpr hh
    rw [ValuationSubring.asympDom_iff_div_mem (hb := hh),
      Differential.mem_convexValuationSubring_iff] at hfh
    rcases hfh with ⟨c, hc, hle⟩
    rw [ValuationSubring.asympDom_iff_div_mem (hb := hgh),
      Differential.mem_convexValuationSubring_iff]
    refine ⟨M.comp g c, M.mem_constantSubfield_comp g hc, ?_⟩
    rw [← M.comp_div, ← M.comp_abs, M.comp_le_iff]
    exact hle

/-- If `M.comp g f ≺ M.comp g h` with respect to `convexValuationSubring K`, then `f ≺ h`. -/
theorem asympStrictDom_of_comp (g : G) {f h : K}
    (hfh : (Differential.convexValuationSubring K).AsympStrictDom (M.comp g f) (M.comp g h)) :
    (Differential.convexValuationSubring K).AsympStrictDom f h := by
  rw [ValuationSubring.asympStrictDom_iff_valuation_lt] at hfh ⊢
  by_contra! hle
  rw [← ValuationSubring.asympDom_iff_valuation_le] at hle
  have hcomp := M.asympDom_comp g hle
  rw [ValuationSubring.asympDom_iff_valuation_le] at hcomp
  exact not_lt_of_ge hcomp hfh

/-- Any unit `u : Gˣ` acts by a bijective order-preserving ring automorphism on `K`. -/
theorem comp_bijective_of_unit (u : Gˣ) : Function.Bijective (M.comp u) := by
  refine ⟨M.comp_injective u, fun y ↦ ⟨M.comp (u⁻¹ : Gˣ) y, ?_⟩⟩
  rw [← M.comp_mul_apply, Units.mul_inv, M.comp_one_apply]

/-- For a unit `u : Gˣ`, `M.comp u c` is a differential constant iff `c` is. -/
theorem mem_constantSubfield_comp_iff_of_unit (u : Gˣ) {c : K} :
    M.comp u c ∈ Differential.constantSubfield K ↔ c ∈ Differential.constantSubfield K := by
  refine ⟨fun hc ↦ ?_, M.mem_constantSubfield_comp u⟩
  have h := M.mem_constantSubfield_comp (u⁻¹ : Gˣ) hc
  rwa [← M.comp_mul_apply, Units.inv_mul, M.comp_one_apply] at h

/-- For a unit `u : Gˣ`, `M.comp u` preserves and reflects `AsympDom` on `convexValuationSubring K`.
-/
theorem asympDom_comp_iff_of_unit (u : Gˣ) {f h : K} :
    (Differential.convexValuationSubring K).AsympDom (M.comp u f) (M.comp u h) ↔
      (Differential.convexValuationSubring K).AsympDom f h := by
  refine ⟨fun hfh ↦ ?_, M.asympDom_comp u⟩
  have h := M.asympDom_comp (u⁻¹ : Gˣ) hfh
  rwa [← M.comp_mul_apply, ← M.comp_mul_apply, Units.inv_mul,
    M.comp_one_apply, M.comp_one_apply] at h

/-- For a unit `u : Gˣ`, `M.comp u` preserves and reflects `AsympStrictDom` on
`convexValuationSubring K`. -/
theorem asympStrictDom_comp_iff_of_unit (u : Gˣ) {f h : K} :
    (Differential.convexValuationSubring K).AsympStrictDom (M.comp u f) (M.comp u h) ↔
      (Differential.convexValuationSubring K).AsympStrictDom f h := by
  refine ⟨M.asympStrictDom_of_comp u, fun hfh ↦ ?_⟩
  rw [ValuationSubring.asympStrictDom_iff_valuation_lt] at hfh ⊢
  by_contra! hle
  rw [← ValuationSubring.asympDom_iff_valuation_le, M.asympDom_comp_iff_of_unit,
    ValuationSubring.asympDom_iff_valuation_le] at hle
  exact not_lt_of_ge hle hfh

end MonoidAction

section GroupAction

variable {G K : Type*} [Group G] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [Differential K] (M : CompMonoid G K)

@[simp, grind =]
theorem comp_inv_apply (g : G) (f : K) : M.comp g⁻¹ (M.comp g f) = f := by
  rw [← M.comp_mul_apply, inv_mul_cancel, M.comp_one_apply]

@[simp, grind =]
theorem comp_apply_inv (g : G) (f : K) : M.comp g (M.comp g⁻¹ f) = f := by
  rw [← M.comp_mul_apply, mul_inv_cancel, M.comp_one_apply]

@[grind =]
theorem mem_constantSubfield_comp_iff (g : G) {c : K} :
    M.comp g c ∈ Differential.constantSubfield K ↔ c ∈ Differential.constantSubfield K :=
  M.mem_constantSubfield_comp_iff_of_unit (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g))

@[grind =]
theorem mem_convexValuationSubring_comp_iff (g : G) {f : K} :
    M.comp g f ∈ Differential.convexValuationSubring K ↔
      f ∈ Differential.convexValuationSubring K := by
  have h := M.asympDom_comp_iff_of_unit (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g))
    (f := f) (h := 1)
  simpa only [M.comp_one_ring, ValuationSubring.asympDom_one_iff] using h

@[grind =]
theorem asympDom_comp_iff (g : G) {f h : K} :
    (Differential.convexValuationSubring K).AsympDom (M.comp g f) (M.comp g h) ↔
      (Differential.convexValuationSubring K).AsympDom f h :=
  M.asympDom_comp_iff_of_unit (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g))

@[grind =]
theorem asympStrictDom_comp_iff (g : G) {f h : K} :
    (Differential.convexValuationSubring K).AsympStrictDom (M.comp g f) (M.comp g h) ↔
      (Differential.convexValuationSubring K).AsympStrictDom f h :=
  M.asympStrictDom_comp_iff_of_unit (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g))

end GroupAction

end CompMonoid

end Hyperseries

/-! ### 3. Integer-iterate shift action and unconditional witness on `LETransseries` -/

namespace LETransseries

/-- Integer-iterate right-composition `ℝ`-algebra automorphism `zpowShift z = upShift ^ z` on
`LETransseries`, where positive `z` iterates `upShift` (`f ↦ f ∘ exp^[z](x)`) and negative `z`
iterates `downShift` (`f ↦ f ∘ log^[|z|](x)`). -/
noncomputable def zpowShift (z : ℤ) : LETransseries ≃ₐ[ℝ] LETransseries :=
  upShift ^ z

@[simp, grind =]
theorem zpowShift_zero : zpowShift 0 = AlgEquiv.refl :=
  zpow_zero upShift

@[simp, grind =]
theorem zpowShift_one : zpowShift 1 = upShift :=
  zpow_one upShift

@[grind =]
theorem zpowShift_neg_one : zpowShift (-1) = downShift := by
  rw [zpowShift, zpow_neg_one, ← upShift_symm]
  rfl

@[simp, grind =]
theorem zpowShift_add (a b : ℤ) (t : LETransseries) :
    zpowShift (a + b) t = zpowShift a (zpowShift b t) := by
  rw [zpowShift, zpowShift, zpowShift, zpow_add, AlgEquiv.mul_apply]

@[simp, grind =]
theorem zpowShift_neg (a : ℤ) : zpowShift (-a) = (zpowShift a).symm :=
  zpow_neg upShift a

@[simp, grind =]
theorem zpowShift_natCast (n : ℕ) : zpowShift n = upShift ^ n :=
  zpow_natCast upShift n

@[simp, grind =]
theorem zpowShift_negSucc (n : ℕ) : zpowShift (Int.negSucc n) = downShift ^ (n + 1) := by
  rw [zpowShift, zpow_negSucc, ← inv_pow]
  rfl

private lemma upShift_pow_strictMono (n : ℕ) : StrictMono (upShift ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact strictMono_id
  | succ m ih =>
    intro u v huv
    rw [pow_succ, AlgEquiv.mul_apply]
    exact ih (upShift_strictMono huv)

private lemma downShift_pow_strictMono (n : ℕ) : StrictMono (downShift ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact strictMono_id
  | succ m ih =>
    intro u v huv
    rw [pow_succ, AlgEquiv.mul_apply]
    exact ih (downShift_strictMono huv)

/-- For every `z : ℤ`, `zpowShift z` is strictly order-preserving. -/
theorem zpowShift_strictMono (z : ℤ) : StrictMono (zpowShift z) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpowShift_natCast]
    exact upShift_pow_strictMono n
  | negSucc n =>
    rw [zpowShift_negSucc]
    exact downShift_pow_strictMono (n + 1)

@[simp, grind =]
theorem zpowShift_lt_iff (z : ℤ) {a b : LETransseries} :
    zpowShift z a < zpowShift z b ↔ a < b :=
  (zpowShift_strictMono z).lt_iff_lt

@[simp, grind =]
theorem zpowShift_le_iff (z : ℤ) {a b : LETransseries} :
    zpowShift z a ≤ zpowShift z b ↔ a ≤ b :=
  (zpowShift_strictMono z).le_iff_le

private lemma deriv_upShift_pow (n : ℕ) (t : LETransseries) :
    deriv ((upShift ^ n) t) = deriv ((upShift ^ n) x) * (upShift ^ n) (deriv t) := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero]
    change deriv t = deriv x * deriv t
    rw [deriv_x, one_mul]
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      ih (upShift t), ih (upShift x), deriv_upShift t, deriv_upShift x, map_mul (upShift ^ m),
      map_mul (upShift ^ m), deriv_x, map_one upShift, map_one (upShift ^ m), mul_one]
    ring

private lemma deriv_downShift_pow (n : ℕ) (t : LETransseries) :
    deriv ((downShift ^ n) t) = deriv ((downShift ^ n) x) * (downShift ^ n) (deriv t) := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero]
    change deriv t = deriv x * deriv t
    rw [deriv_x, one_mul]
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      ih (downShift t), ih (downShift x), deriv_downShift t, deriv_downShift x,
      map_mul (downShift ^ m), map_mul (downShift ^ m), deriv_x, map_one downShift,
      map_one (downShift ^ m), mul_one]
    ring

private lemma deriv_zpowShift (z : ℤ) (t : LETransseries) :
    deriv (zpowShift z t) = deriv (zpowShift z x) * zpowShift z (deriv t) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpowShift_natCast]
    exact deriv_upShift_pow n t
  | negSucc n =>
    rw [zpowShift_negSucc]
    exact deriv_downShift_pow (n + 1) t

private noncomputable def zpowShiftOrderRingHom (z : ℤ) : LETransseries →+*o LETransseries where
  toRingHom := (zpowShift z : LETransseries ≃+* LETransseries).toRingHom
  monotone' := (zpowShift_strictMono z).monotone

/-- Canonical `Hyperseries.CompMonoid` instance on `(Multiplicative ℤ, LETransseries)` with
distinguished coordinate `idElem := LETransseries.x` and shift action `z ↦ zpowShift z`. -/
noncomputable def compMonoid : Hyperseries.CompMonoid (Multiplicative ℤ) LETransseries where
  comp z := zpowShiftOrderRingHom z.toAdd
  idElem := x
  comp_one f := by
    change zpowShift (0 : ℤ) f = f
    rw [zpowShift_zero, AlgEquiv.coe_refl, id_eq]
  comp_mul g h f := by
    change zpowShift (g.toAdd + h.toAdd) f = zpowShift g.toAdd (zpowShift h.toAdd f)
    exact zpowShift_add g.toAdd h.toAdd f
  comp_deriv g f := deriv_zpowShift g.toAdd f

@[simp, grind =]
theorem compMonoid_idElem : compMonoid.idElem = x := by
  rfl

@[simp, grind =]
theorem compMonoid_comp (z : Multiplicative ℤ) (f : LETransseries) :
    compMonoid.comp z f = zpowShift z.toAdd f := by
  rfl

/-- Unconditional `0`-axiom non-degenerate witness for `LETransseries` right-composition shifts:
1. Strict chain separation `downShift x < x ∧ x < upShift x`.
2. Iterated-logarithm shift `upShift (iterLog 1) = x` and `downShift x = iterLog 1`.
3. Nontrivial differential chain rule `(upShift x⁻¹)′ = -(upShift x)⁻¹`.
4. Strict asymptotic separation `downShift x ≺ x ≺ upShift x` in `convexValuationSubring`. -/
theorem exists_hyperseries_comp_witness :
    (downShift x < x ∧ x < upShift x) ∧
      (upShift (iterLog 1) = x ∧ downShift x = iterLog 1) ∧
      (upShift x⁻¹)′ = -(upShift x)⁻¹ ∧
      ((Differential.convexValuationSubring LETransseries).AsympStrictDom
          (downShift x) x ∧
        (Differential.convexValuationSubring LETransseries).AsympStrictDom
          x (upShift x)) := by
  have hdown_eq : downShift x = iterLog 1 := by
    rw [← iterLog_zero, downShift_iterLog]
  have hup_eq : upShift (iterLog 1) = x := by
    rw [upShift_iterLog_succ, iterLog_zero]
  have hsep : downShift x < x ∧ x < upShift x := by
    refine ⟨?_, lt_upShift_of_gt_real (real_lt_iterLog 0)⟩
    rw [hdown_eq, ← iterLog_zero]
    exact iterLog_succ_lt 0
  have hderiv_inv : (upShift x⁻¹)′ = -(upShift x)⁻¹ := by
    have hx_ne : x ≠ 0 := x_pos.ne'
    have hx_inv_deriv : deriv x⁻¹ = -x⁻¹ ^ 2 := by
      have hmul := congrArg deriv (mul_inv_cancel₀ hx_ne)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_x, mul_one,
        Derivation.map_one_eq_zero] at hmul
      have h1 : x * deriv x⁻¹ = -x⁻¹ := eq_neg_of_add_eq_zero_left hmul
      calc
        deriv x⁻¹ = x⁻¹ * (x * deriv x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul]
        _ = x⁻¹ * (-x⁻¹) := by rw [h1]
        _ = -x⁻¹ ^ 2 := by ring
    change deriv (upShift x⁻¹) = -(upShift x)⁻¹
    rw [deriv_upShift, hx_inv_deriv, map_neg, map_pow, map_inv₀]
    have hup_ne : upShift x ≠ 0 := (x_pos.trans hsep.2).ne'
    field_simp [hup_ne]
  have h_log1_lt_x : (Differential.convexValuationSubring LETransseries).AsympStrictDom
      (iterLog 1) x := by
    have hdiv_not_mem : x / iterLog 1 ∉ Differential.convexValuationSubring LETransseries := by
      intro hmem
      rw [Differential.mem_convexValuationSubring_iff] at hmem
      rcases hmem with ⟨c, hc, hle⟩
      rw [Differential.mem_constantSubfield_iff] at hc
      obtain ⟨r, rfl⟩ := deriv_eq_zero_iff.mp hc
      have hx_div_pos : 0 < x / iterLog 1 := div_pos x_pos (iterLog_pos 1)
      have hle_r : x / iterLog 1 ≤ algebraMap ℝ LETransseries r := by
        rwa [abs_of_pos hx_div_pos] at hle
      have hx_le : x ≤ algebraMap ℝ LETransseries r * iterLog 1 :=
        (div_le_iff₀ (iterLog_pos 1)).mp hle_r
      let g : LETransseries := algebraMap ℝ LETransseries (r + 1) * iterLog 1 - x
      have hg_gt_real : ∀ d : ℝ, algebraMap ℝ LETransseries d < g := fun d ↦ by
        have hsub : iterLog 1 ≤ g := by
          have hadd : algebraMap ℝ LETransseries (r + 1) * iterLog 1 =
              algebraMap ℝ LETransseries r * iterLog 1 + iterLog 1 := by
            rw [map_add, map_one, add_mul, one_mul]
          linarith
        exact (real_lt_iterLog 1 d).trans_le hsub
      have hg_deriv_pos : 0 < deriv g := deriv_pos_of_gt_real hg_gt_real
      have hg_deriv_eq : deriv g = algebraMap ℝ LETransseries (r + 1) * x⁻¹ - 1 := by
        have h1 : deriv (algebraMap ℝ LETransseries (r + 1) * iterLog 1) =
            algebraMap ℝ LETransseries (r + 1) * deriv (iterLog 1) := by
          rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
        have h2 : deriv (iterLog 1) = x⁻¹ := by
          rw [deriv_iterLog 1, Finset.prod_range_one, iterLog_zero]
        change deriv (algebraMap ℝ LETransseries (r + 1) * iterLog 1 - x) = _
        rw [map_sub, h1, h2, deriv_x]
      have hx_gt : algebraMap ℝ LETransseries (r + 1) < x := by
        simpa [iterLog_zero] using real_lt_iterLog 0 (r + 1)
      have hmul_lt : algebraMap ℝ LETransseries (r + 1) * x⁻¹ < 1 := by
        calc
          algebraMap ℝ LETransseries (r + 1) * x⁻¹ < x * x⁻¹ :=
            mul_lt_mul_of_pos_right hx_gt (inv_pos.mpr x_pos)
          _ = 1 := mul_inv_cancel₀ x_pos.ne'
      linarith
    rw [ValuationSubring.asympStrictDom_iff_dom_and_not_dom,
      ValuationSubring.asympDom_iff_div_mem (hb := x_pos.ne'),
      ValuationSubring.asympDom_iff_div_mem (hb := (iterLog_pos 1).ne')]
    refine ⟨?_, hdiv_not_mem⟩
    rw [Differential.mem_convexValuationSubring_iff]
    refine ⟨1, (Differential.constantSubfield LETransseries).one_mem, ?_⟩
    have hdiv_pos : 0 < iterLog 1 / x := div_pos (iterLog_pos 1) x_pos
    have hdiv_lt : iterLog 1 / x < 1 := (div_lt_one x_pos).mpr (by simpa using iterLog_succ_lt 0)
    rw [abs_of_pos hdiv_pos]
    simpa only [map_one] using hdiv_lt.le
  have hasymp1 : (Differential.convexValuationSubring LETransseries).AsympStrictDom
      (downShift x) x := by
    rwa [hdown_eq]
  have hasymp2 : (Differential.convexValuationSubring LETransseries).AsympStrictDom
      x (upShift x) := by
    have h := (compMonoid.asympStrictDom_comp_iff (Multiplicative.ofAdd (1 : ℤ))
      (f := iterLog 1) (h := x)).mpr h_log1_lt_x
    have h1 : compMonoid.comp (Multiplicative.ofAdd (1 : ℤ)) (iterLog 1) = x := by
      rw [compMonoid_comp, toAdd_ofAdd, zpowShift_one, hup_eq]
    have h2 : compMonoid.comp (Multiplicative.ofAdd (1 : ℤ)) x = upShift x := by
      rw [compMonoid_comp, toAdd_ofAdd, zpowShift_one]
    rwa [h1, h2] at h
  exact ⟨hsep, ⟨hup_eq, hdown_eq⟩, hderiv_inv, ⟨hasymp1, hasymp2⟩⟩

end LETransseries

end HahnSeries
