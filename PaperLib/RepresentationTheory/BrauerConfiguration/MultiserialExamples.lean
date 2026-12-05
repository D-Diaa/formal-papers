module

public import PaperLib.RepresentationTheory.BrauerConfiguration.SpecialMultiserial
public import Mathlib.Algebra.DualNumber
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import TauCeti.RingTheory.TrivSqZeroExt
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Concrete Separation Witnesses for Multiserial and Biserial Algebras

This file constructs the five concrete `ℚ`-algebra witnesses separating every strict inclusion in
the multiserial and biserial module/ring hierarchy established in
`PaperLib.RepresentationTheory.BrauerConfiguration.SpecialMultiserial`:

1. **`DualNumber ℚ`**: regular module uniserial and ring left special biserial, not semisimple.
2. **`ℚ × ℚ`**: ring left special biserial, while the regular module is not uniserial.
3. **`TrivSqZeroExt ℚ (ℚ × ℚ)`**: local left special biserial algebra, regular module not uniserial.
4. **`TrivSqZeroExt ℚ (Fin 3 → ℚ)`**: local left special multiserial algebra, not (left) biserial.
5. **`Ring.BiserialBoundQuiverAlg = ℚ Q ⧸ ⟨γ α - γ' β⟩`** on `{1, 2, 2', 3, 4}`: left Artinian
   algebra that is left biserial, while `P(1)` is not special multiserial, so the algebra is
   neither left special multiserial nor left special biserial.

## Main declarations
* `TrivSqZeroExt.jacobson_eq_ker_fstHom`, `DualNumber.instIsUniserialRat`,
  `DualNumber.instIsLeftSpecialBiserialRat`, `DualNumber.not_isSemisimpleRing_rat`,
  `Ring.instIsLeftSpecialBiserialRatProd`, `Module.not_isUniserial_rat_prod`.
* `TrivSqZeroExt.instIsSpecialBiserialRatProd`, `TrivSqZeroExt.instIsLeftSpecialBiserialRatProd`,
  `TrivSqZeroExt.not_isUniserial_rat_prod`, `TrivSqZeroExt.instIsSpecialMultiserialRatFinThree`,
  `TrivSqZeroExt.instIsLeftSpecialMultiserialRatFinThree`,
  `TrivSqZeroExt.not_isBiserial_rat_fin_three`, `TrivSqZeroExt.not_isLeftBiserial_rat_fin_three`.
* `Ring.BiserialQuiverVertex`, `Ring.BiserialQuiverArrow`, `Ring.biserialRel`,
  `Ring.biserialRelIdeal`, `Ring.BiserialBoundQuiverAlg`,
  `Ring.BiserialBoundQuiverAlg.instIsLeftBiserial`,
  `Ring.BiserialBoundQuiverAlg.not_isSpecialMultiserial_vertexProjective_v1`,
  `Ring.BiserialBoundQuiverAlg.not_isLeftSpecialMultiserial`,
  `Ring.BiserialBoundQuiverAlg.not_isLeftSpecialBiserial`.
-/

public section

/-! ### Square-zero extensions over a field -/

namespace TrivSqZeroExt
private theorem isUniserial_span_singleton {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (v : M) : Module.IsUniserial K ↥(Submodule.span K ({v} : Set M)) := by
  let f : K →ₗ[K] ↥(Submodule.span K ({v} : Set M)) :=
    (LinearMap.toSpanSingleton K M v).codRestrict _
      fun c ↦ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  exact Module.IsUniserial.of_surjective (f := f) fun ⟨x, hx⟩ ↦
    let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx; ⟨c, Subtype.ext hc⟩

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M]
  [IsCentralScalar K M]

variable (K M) in
private def zeroFstIdeal : Ideal (TrivSqZeroExt K M) :=
  RingHom.ker (fstHom K K M).toRingHom

private theorem le_zeroFstIdeal_of_ne_top {I : Ideal (TrivSqZeroExt K M)} (hI : I ≠ ⊤) :
    I ≤ zeroFstIdeal K M := fun x hx ↦ by
  change x.fst = 0; by_contra hfst
  exact hI (I.eq_top_of_isUnit_mem hx (isUnit_iff_isUnit_fst.mpr (IsUnit.mk0 x.fst hfst)))

private theorem isCoatom_zeroFstIdeal : IsCoatom (zeroFstIdeal K M) := by
  refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · exact one_ne_zero (α := K) (show (1 : TrivSqZeroExt K M) ∈ zeroFstIdeal K M from
      htop ▸ Submodule.mem_top)
  · by_contra hJtop; exact hJ.not_ge (le_zeroFstIdeal_of_ne_top hJtop)

/-- Over a field `K`, the Jacobson radical of `TrivSqZeroExt K M` as a left module over itself is
the ideal `{x | x.fst = 0}`. -/
theorem jacobson_eq_ker_fstHom :
    Module.jacobson (TrivSqZeroExt K M) (TrivSqZeroExt K M) =
      RingHom.ker (fstHom K K M).toRingHom := by
  change sInf {J : Ideal (TrivSqZeroExt K M) | IsCoatom J} = zeroFstIdeal K M
  refine le_antisymm (sInf_le isCoatom_zeroFstIdeal) (le_sInf fun J hJ ↦ ?_)
  rcases eq_or_lt_of_le (le_zeroFstIdeal_of_ne_top hJ.1) with rfl | hlt
  · exact le_rfl
  · exact absurd (hJ.2 _ hlt) isCoatom_zeroFstIdeal.1

private def inrIdeal (W : Submodule K M) : Ideal (TrivSqZeroExt K M) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], W.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨rfl, W.zero_mem⟩
  smul_mem' r {x} hx := ⟨by change (r * x).fst = 0; rw [fst_mul, hx.1, mul_zero], by
    change (r * x).snd ∈ W
    rw [snd_mul, hx.1, MulOpposite.op_zero, zero_smul, add_zero]
    exact W.smul_mem r.fst hx.2⟩

private theorem mem_inrIdeal_iff {W : Submodule K M} {x : TrivSqZeroExt K M} :
    x ∈ inrIdeal W ↔ x.fst = 0 ∧ x.snd ∈ W := Iff.rfl

private def sndSubmodule (I : Ideal (TrivSqZeroExt K M)) : Submodule K M where
  carrier := {m | (inr m : TrivSqZeroExt K M) ∈ I}
  add_mem' ha hb := by change inr (_ + _) ∈ I; rw [inr_add]; exact I.add_mem ha hb
  zero_mem' := by change inr 0 ∈ I; rw [inr_zero]; exact I.zero_mem
  smul_mem' c {m} hm := by
    have hmul : (inl c : TrivSqZeroExt K M) * inr m = inr (c • m) := by ext <;> simp
    simpa [hmul] using I.mul_mem_left (inl c) hm

private instance instRingHomSurjectiveFstHom :
    RingHomSurjective (fstHom K K M).toRingHom := ⟨fun c ↦ ⟨inl c, rfl⟩⟩

private def sndLinear {I : Ideal (TrivSqZeroExt K M)} (hI : I ≤ zeroFstIdeal K M) :
    ↥I →ₛₗ[(fstHom K K M).toRingHom] ↥(sndSubmodule I) where
  toFun x := ⟨x.1.snd, by
    have heq : (inr x.1.snd : TrivSqZeroExt K M) = x.1 := by
      ext <;> simp [show x.1.fst = 0 from hI x.2]
    exact show (inr x.1.snd : TrivSqZeroExt K M) ∈ I from heq ▸ x.2⟩
  map_add' _ _ := rfl
  map_smul' r x := Subtype.ext (by
    change (r * x.1).snd = r.fst • x.1.snd; simp [snd_mul, show x.1.fst = 0 from hI x.2])

private theorem sndLinear_bijective {I : Ideal (TrivSqZeroExt K M)} (hI : I ≤ zeroFstIdeal K M) :
    Function.Bijective (sndLinear hI) :=
  ⟨fun x y hxy ↦ Subtype.ext (TrivSqZeroExt.ext ((hI x.2).trans (hI y.2).symm)
    (congrArg Subtype.val hxy)), fun m ↦ ⟨⟨inr m.1, m.2⟩, Subtype.ext rfl⟩⟩

private theorem isUniserial_inrIdeal_iff (W : Submodule K M) :
    Module.IsUniserial (TrivSqZeroExt K M) ↥(inrIdeal W) ↔ Module.IsUniserial K ↥W := by
  have hle : inrIdeal W ≤ zeroFstIdeal K M := fun _ hx ↦ hx.1
  have hsnd : sndSubmodule (inrIdeal W) = W := by ext m; simp [sndSubmodule, inrIdeal]
  rw [LinearMap.isUniserial_iff_of_bijective (sndLinear hle) (sndLinear_bijective hle), hsnd]

variable (K) in
private abbrev lineIdeal (v : M) : Ideal (TrivSqZeroExt K M) :=
  inrIdeal (Submodule.span K ({v} : Set M))

private theorem isUniserial_lineIdeal (v : M) :
    Module.IsUniserial (TrivSqZeroExt K M) ↥(lineIdeal K v) :=
  (isUniserial_inrIdeal_iff _).mpr (isUniserial_span_singleton v)

private theorem iSup_lineIdeal_eq_jacobson {m : ℕ} (v : Fin m → M)
    (hspan : ∀ x : M, x ∈ ⨆ i, Submodule.span K ({v i} : Set M)) :
    (⨆ i, lineIdeal K (v i)) = Module.jacobson (TrivSqZeroExt K M) (TrivSqZeroExt K M) := by
  rw [jacobson_eq_ker_fstHom]
  refine le_antisymm (iSup_le fun i _ hx ↦ hx.1) fun x hx ↦ ?_
  have hxfst : x.fst = 0 := hx
  have hle : (⨆ i, Submodule.span K ({v i} : Set M)) ≤ sndSubmodule (⨆ i, lineIdeal K (v i)) :=
    iSup_le fun i y hy ↦ Submodule.mem_iSup_of_mem i (mem_inrIdeal_iff.mpr ⟨rfl, hy⟩)
  have hx_eq : (inr x.snd : TrivSqZeroExt K M) = x := by ext <;> simp [hxfst]
  exact hx_eq ▸ hle (hspan x.snd)

private theorem lineIdeal_inf_eq_bot {u w : M}
    (hdisj : Submodule.span K ({u} : Set M) ⊓ Submodule.span K ({w} : Set M) = ⊥) :
    lineIdeal K u ⊓ lineIdeal K w = ⊥ := by
  rw [eq_bot_iff]; intro x ⟨hxu, hxw⟩; rw [Submodule.mem_bot]
  have hsnd : x.snd ∈ (⊥ : Submodule K M) :=
    hdisj ▸ ⟨(mem_inrIdeal_iff.mp hxu).2, (mem_inrIdeal_iff.mp hxw).2⟩
  exact TrivSqZeroExt.ext (mem_inrIdeal_iff.mp hxu).1 ((Submodule.mem_bot K).mp hsnd)

end TrivSqZeroExt

/-! ### Witness (i): `DualNumber ℚ` -/

namespace DualNumber

/-- The regular module of `DualNumber ℚ` is uniserial: its ideals form `⊥ ≤ ℚ ε ≤ ⊤`. -/
instance instIsUniserialRat : Module.IsUniserial (DualNumber ℚ) (DualNumber ℚ) := by
  refine ⟨fun I₁ I₂ ↦ ?_⟩
  by_cases h1 : I₁ = ⊤
  · exact Or.inr (h1 ▸ le_top)
  · by_cases h2 : I₂ = ⊤
    · exact Or.inl (h2 ▸ le_top)
    · let J := TrivSqZeroExt.lineIdeal ℚ (1 : ℚ)
      have hJ : TrivSqZeroExt.zeroFstIdeal ℚ ℚ ≤ J := fun x hx ↦ ⟨hx, by simp⟩
      have huniJ := TrivSqZeroExt.isUniserial_lineIdeal (K := ℚ) (1 : ℚ)
      exact (huniJ.le_total (I₁.comap J.subtype) (I₂.comap J.subtype)).imp
        (fun h x hx ↦ @h ⟨x, hJ (TrivSqZeroExt.le_zeroFstIdeal_of_ne_top h1 hx)⟩ hx)
        (fun h x hx ↦ @h ⟨x, hJ (TrivSqZeroExt.le_zeroFstIdeal_of_ne_top h2 hx)⟩ hx)

/-- `DualNumber ℚ` is left special biserial because it is a local uniserial ring. -/
instance instIsLeftSpecialBiserialRat : Ring.IsLeftSpecialBiserial (DualNumber ℚ) := inferInstance

/-- `DualNumber ℚ` is not a semisimple ring because `ε ≠ 0` lies in its Jacobson radical. -/
theorem not_isSemisimpleRing_rat : ¬ IsSemisimpleRing (DualNumber ℚ) := fun hss ↦ by
  have hbot := @Module.jacobson_eq_bot_of_isSemisimpleModule
    (DualNumber ℚ) (DualNumber ℚ) _ _ _ hss
  have heps : (DualNumber.eps : DualNumber ℚ) ∈
      Module.jacobson (DualNumber ℚ) (DualNumber ℚ) := by
    rw [TrivSqZeroExt.jacobson_eq_ker_fstHom]; exact DualNumber.fst_eps
  rw [hbot, Submodule.mem_bot] at heps
  exact one_ne_zero (α := ℚ) (by simpa using congrArg TrivSqZeroExt.snd heps)

end DualNumber

/-! ### Witness (ii): `ℚ × ℚ` -/
private theorem isUniserial_span_of_exists_mul {R : Type*} [CommRing R] {e : R}
    (hunit : ∀ y : R, y ∈ Ideal.span ({e} : Set R) → y ≠ 0 → ∃ u : R, u * y = e) :
    Module.IsUniserial R ↥(Ideal.span ({e} : Set R)) := by
  refine ⟨fun N₁ N₂ ↦ ?_⟩
  by_cases hN : N₁ = ⊥
  · exact Or.inl (hN ▸ bot_le)
  · refine Or.inr (le_top.trans (eq_top_iff.mpr fun x _ ↦ ?_).ge)
    obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨u, hu⟩ := hunit y.1 y.2 (fun h ↦ hy0 (Subtype.ext h))
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp x.2
    have hx : x = (s * u) • y :=
      Subtype.ext (by change x.1 = (s * u) * y.1; rw [mul_assoc, hu, hs])
    exact hx ▸ N₁.smul_mem _ hyN

namespace Ring

/-- `ℚ × ℚ` is left special biserial via `1 = (1, 0) + (0, 1)`. -/
instance instIsLeftSpecialBiserialRatProd : Ring.IsLeftSpecialBiserial (ℚ × ℚ) := by
  have hidem_rat (c : ℚ) (hc : c * c = c) : c = 0 ∨ c = 1 :=
    (mul_eq_zero.mp (by rw [mul_sub, mul_one, hc, sub_self] : c * (c - 1) = 0)).imp
      id sub_eq_zero.mp
  refine ⟨2, ![((1 : ℚ), (0 : ℚ)), (0, 1)],
    ⟨⟨fun i ↦ by fin_cases i <;> ext <;> simp,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩,
      by rw [Fin.sum_univ_two]; ext <;> simp⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> rw [TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
    · refine ⟨by ext <;> simp, fun h ↦ one_ne_zero (α := ℚ) (by simpa using congrArg Prod.fst h),
        fun f hf hmul _ ↦ ?_⟩
      have hf2 : f.2 = 0 := by simpa using (congrArg Prod.snd hmul).symm
      exact (hidem_rat f.1 (congrArg Prod.fst hf.eq)).imp (Prod.ext · hf2) (Prod.ext · hf2)
    · refine ⟨by ext <;> simp, fun h ↦ one_ne_zero (α := ℚ) (by simpa using congrArg Prod.snd h),
        fun f hf hmul _ ↦ ?_⟩
      have hf1 : f.1 = 0 := by simpa using (congrArg Prod.fst hmul).symm
      exact (hidem_rat f.2 (congrArg Prod.snd hf.eq)).imp (Prod.ext hf1) (Prod.ext hf1)
  · fin_cases i
    · change Module.IsSpecialBiserial (ℚ × ℚ) ↥(Ideal.span {((1 : ℚ), (0 : ℚ))})
      have : Module.IsUniserial (ℚ × ℚ) ↥(Ideal.span {((1 : ℚ), (0 : ℚ))}) :=
        isUniserial_span_of_exists_mul fun y hy hy0 ↦ by
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
          have hy2 : y.2 = 0 := by simpa using (congrArg Prod.snd hr).symm
          exact ⟨(y.1⁻¹, 0), Prod.ext (inv_mul_cancel₀ fun h1 ↦ hy0 (Prod.ext h1 hy2)) (by simp)⟩
      infer_instance
    · change Module.IsSpecialBiserial (ℚ × ℚ) ↥(Ideal.span {((0 : ℚ), (1 : ℚ))})
      have : Module.IsUniserial (ℚ × ℚ) ↥(Ideal.span {((0 : ℚ), (1 : ℚ))}) :=
        isUniserial_span_of_exists_mul fun y hy hy0 ↦ by
          obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy
          have hy1 : y.1 = 0 := by simpa using (congrArg Prod.fst hr).symm
          exact ⟨(0, y.2⁻¹), Prod.ext (by simp) (inv_mul_cancel₀ fun h2 ↦ hy0 (Prod.ext hy1 h2))⟩
      infer_instance

end Ring

/-- The regular module of `ℚ × ℚ` is not uniserial. -/
theorem Module.not_isUniserial_rat_prod : ¬ Module.IsUniserial (ℚ × ℚ) (ℚ × ℚ) := fun huni ↦ by
  rcases huni.le_total (Ideal.span {((1 : ℚ), (0 : ℚ))})
    (Ideal.span {((0 : ℚ), (1 : ℚ))}) with h12 | h21
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h12 (Ideal.subset_span rfl))
    exact one_ne_zero (α := ℚ) (by simpa using (congrArg Prod.fst hr).symm)
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h21 (Ideal.subset_span rfl))
    exact one_ne_zero (α := ℚ) (by simpa using (congrArg Prod.snd hr).symm)

/-! ### Witness (iii): `TrivSqZeroExt ℚ (ℚ × ℚ)` -/

namespace TrivSqZeroExt

/-- `TrivSqZeroExt ℚ (ℚ × ℚ)` is a special biserial module over itself. -/
instance instIsSpecialBiserialRatProd :
    Module.IsSpecialBiserial (TrivSqZeroExt ℚ (ℚ × ℚ)) (TrivSqZeroExt ℚ (ℚ × ℚ)) := by
  let v : Fin 2 → ℚ × ℚ := ![((1 : ℚ), (0 : ℚ)), (0, 1)]
  refine Module.IsSpecialBiserial.of_card_le_two (ι := Fin 2) (by decide)
    (fun i ↦ lineIdeal ℚ (v i)) (fun i ↦ isUniserial_lineIdeal (v i))
    (iSup_lineIdeal_eq_jacobson v fun x ↦ ?_) (fun i j hij ↦ Or.inl (lineIdeal_inf_eq_bot ?_))
  · have hx : x = x.1 • v 0 + x.2 • v 1 := by ext <;> simp [v]
    rw [hx]
    exact add_mem
      (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ x.1 (Submodule.subset_span rfl)))
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ x.2 (Submodule.subset_span rfl)))
  · rw [eq_bot_iff]; intro x ⟨hxi, hxj⟩; rw [Submodule.mem_bot]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxi
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hxj
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Prod.ext (by simpa [v] using (congrArg Prod.fst hd).symm)
        (by simpa [v] using (congrArg Prod.snd hc).symm)
    · exact Prod.ext (by simpa [v] using (congrArg Prod.fst hc).symm)
        (by simpa [v] using (congrArg Prod.snd hd).symm)

/-- The local algebra `TrivSqZeroExt ℚ (ℚ × ℚ)` is left special biserial. -/
instance instIsLeftSpecialBiserialRatProd :
    Ring.IsLeftSpecialBiserial (TrivSqZeroExt ℚ (ℚ × ℚ)) :=
  Ring.isLeftSpecialBiserial_iff_isSpecialBiserial.mpr inferInstance

/-- The regular module of `TrivSqZeroExt ℚ (ℚ × ℚ)` is not uniserial. -/
theorem not_isUniserial_rat_prod :
    ¬ Module.IsUniserial (TrivSqZeroExt ℚ (ℚ × ℚ)) (TrivSqZeroExt ℚ (ℚ × ℚ)) := fun huni ↦ by
  rcases huni.le_total (lineIdeal ℚ ((1 : ℚ), (0 : ℚ)))
    (lineIdeal ℚ ((0 : ℚ), (1 : ℚ))) with h12 | h21
  · have hmem := @h12 (inr ((1 : ℚ), (0 : ℚ))) ⟨rfl, Submodule.subset_span rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_inrIdeal_iff.mp hmem).2
    exact one_ne_zero (α := ℚ) (by simpa using (congrArg Prod.fst hc).symm)
  · have hmem := @h21 (inr ((0 : ℚ), (1 : ℚ))) ⟨rfl, Submodule.subset_span rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_inrIdeal_iff.mp hmem).2
    exact one_ne_zero (α := ℚ) (by simpa using (congrArg Prod.snd hc).symm)

/-! ### Witness (iv): `TrivSqZeroExt ℚ (Fin 3 → ℚ)` -/

/-- `TrivSqZeroExt ℚ (Fin 3 → ℚ)` is a special multiserial module over itself. -/
instance instIsSpecialMultiserialRatFinThree :
    Module.IsSpecialMultiserial (TrivSqZeroExt ℚ (Fin 3 → ℚ))
      (TrivSqZeroExt ℚ (Fin 3 → ℚ)) := by
  let v : Fin 3 → Fin 3 → ℚ := fun i ↦ Pi.single i 1
  refine ⟨3, fun i ↦ lineIdeal ℚ (v i), fun i ↦ isUniserial_lineIdeal (v i),
    iSup_lineIdeal_eq_jacobson v fun x ↦ ?_, fun i j hij ↦ Or.inl (lineIdeal_inf_eq_bot ?_)⟩
  · have hx : x = ∑ i : Fin 3, x i • v i := by ext k; simp [v, Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ (x i) (Submodule.subset_span rfl))
  · rw [eq_bot_iff]; intro x ⟨hxi, hxj⟩; rw [Submodule.mem_bot]
    obtain ⟨ci, hci⟩ := Submodule.mem_span_singleton.mp hxi
    obtain ⟨cj, hcj⟩ := Submodule.mem_span_singleton.mp hxj
    ext k
    by_cases hki : k = i
    · subst hki; simpa [v, Pi.single_eq_of_ne hij] using (congrFun hcj k).symm
    · simpa [v, Pi.single_eq_of_ne hki] using (congrFun hci k).symm

/-- The local algebra `TrivSqZeroExt ℚ (Fin 3 → ℚ)` is left special multiserial. -/
instance instIsLeftSpecialMultiserialRatFinThree :
    Ring.IsLeftSpecialMultiserial (TrivSqZeroExt ℚ (Fin 3 → ℚ)) :=
  Ring.isLeftSpecialMultiserial_iff_isSpecialMultiserial.mpr inferInstance

/-- The regular module of `TrivSqZeroExt ℚ (Fin 3 → ℚ)` is not biserial. -/
theorem not_isBiserial_rat_fin_three :
    ¬ Module.IsBiserial (TrivSqZeroExt ℚ (Fin 3 → ℚ)) (TrivSqZeroExt ℚ (Fin 3 → ℚ)) := by
  rintro ⟨U, V, hU, hV, hsup⟩
  have hrad : U ⊔ V = zeroFstIdeal ℚ (Fin 3 → ℚ) := hsup.trans jacobson_eq_ker_fstHom
  have hUle : U ≤ zeroFstIdeal ℚ (Fin 3 → ℚ) := le_sup_left.trans hrad.le
  have hVle : V ≤ zeroFstIdeal ℚ (Fin 3 → ℚ) := le_sup_right.trans hrad.le
  obtain ⟨u, hu⟩ := ((LinearMap.isUniserial_iff_of_bijective (sndLinear hUle)
    (sndLinear_bijective hUle)).mp hU).exists_span_singleton_eq_top
  obtain ⟨v, hv⟩ := ((LinearMap.isUniserial_iff_of_bijective (sndLinear hVle)
    (sndLinear_bijective hVle)).mp hV).exists_span_singleton_eq_top
  have hbasis : ∀ k : Fin 3, ∃ a b : ℚ, Pi.single k (1 : ℚ) = a • u.1 + b • v.1 := fun k ↦ by
    have hmem : (inr (Pi.single k (1 : ℚ)) : TrivSqZeroExt ℚ (Fin 3 → ℚ)) ∈ U ⊔ V := by
      rw [hrad]; rfl
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show sndLinear hUle ⟨y, hy⟩ ∈ Submodule.span ℚ {u} from hu ▸ Submodule.mem_top)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (show sndLinear hVle ⟨z, hz⟩ ∈ Submodule.span ℚ {v} from hv ▸ Submodule.mem_top)
    exact ⟨a, b, (congrArg snd hyz).symm.trans
      (congrArg₂ (· + ·) (congrArg Subtype.val ha).symm (congrArg Subtype.val hb).symm)⟩
  choose a b hab using hbasis
  let p (i j : Fin 3) : ℚ := (Pi.single i (1 : ℚ) : Fin 3 → ℚ) j
  have hp (i j : Fin 3) : p i j = a i * u.1 j + b i * v.1 j := by
    simpa [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hab i) j
  have hdet : p 0 0 * (p 1 1 * p 2 2 - p 1 2 * p 2 1) -
      p 0 1 * (p 1 0 * p 2 2 - p 1 2 * p 2 0) +
      p 0 2 * (p 1 0 * p 2 1 - p 1 1 * p 2 0) = 0 := by simp only [hp]; ring
  simp [p] at hdet

/-- `TrivSqZeroExt ℚ (Fin 3 → ℚ)` is not left biserial. -/
theorem not_isLeftBiserial_rat_fin_three :
    ¬ Ring.IsLeftBiserial (TrivSqZeroExt ℚ (Fin 3 → ℚ)) := by
  rw [Ring.isLeftBiserial_iff_isBiserial]; exact not_isBiserial_rat_fin_three

end TrivSqZeroExt

/-! ### Witness (v): Bound-quiver algebra `R₅ = ℚ Q ⧸ ⟨γ α - γ' β⟩` -/

namespace Ring
section BoundQuiverWitness

open TauCeti TauCeti.PathAlgebra

/-- The five vertices `{1, 2, 2', 3, 4}` of the diamond-tail bound quiver. -/
inductive BiserialQuiverVertex : Type
  | v1 | v2 | v2' | v3 | v4
  deriving DecidableEq

/-- `Fintype` structure on the five-vertex diamond-tail quiver. -/
instance instFintypeBiserialQuiverVertex : Fintype BiserialQuiverVertex where
  elems := {.v1, .v2, .v2', .v3, .v4}
  complete := by rintro (_ | _ | _ | _ | _) <;> simp

/-- The arrows `α : 1 → 2`, `β : 1 → 2'`, `γ : 2 → 3`, `γ' : 2' → 3`, and `δ : 3 → 4`. -/
inductive BiserialQuiverArrow : BiserialQuiverVertex → BiserialQuiverVertex → Type
  | alpha : BiserialQuiverArrow .v1 .v2
  | beta : BiserialQuiverArrow .v1 .v2'
  | gamma : BiserialQuiverArrow .v2 .v3
  | gamma' : BiserialQuiverArrow .v2' .v3
  | delta : BiserialQuiverArrow .v3 .v4
  deriving DecidableEq

/-- `Quiver` structure on `BiserialQuiverVertex` with arrows `BiserialQuiverArrow`. -/
instance instQuiverBiserialQuiverVertex : Quiver BiserialQuiverVertex where
  Hom := BiserialQuiverArrow

/-- The commutativity relation `γ α - γ' β` in `pathAlgebra ℚ BiserialQuiverVertex`. -/
noncomputable def biserialRel : pathAlgebra ℚ BiserialQuiverVertex :=
  open BiserialQuiverArrow in
  ofPath ⟨.v1, .v3, (Quiver.Hom.toPath alpha).comp (Quiver.Hom.toPath gamma)⟩ -
    ofPath ⟨.v1, .v3, (Quiver.Hom.toPath beta).comp (Quiver.Hom.toPath gamma')⟩

/-- Definitional unfolding of `Ring.biserialRel`. -/
lemma biserialRel_def : biserialRel =
    ofPath ⟨.v1, .v3, (Quiver.Hom.toPath BiserialQuiverArrow.alpha).comp
        (Quiver.Hom.toPath BiserialQuiverArrow.gamma)⟩ -
      ofPath ⟨.v1, .v3, (Quiver.Hom.toPath BiserialQuiverArrow.beta).comp
        (Quiver.Hom.toPath BiserialQuiverArrow.gamma')⟩ := by rfl

/-- The two-sided relation ideal `⟨γ α - γ' β⟩` as an `Ideal` of the path algebra. -/
noncomputable abbrev biserialRelIdeal : Ideal (pathAlgebra ℚ BiserialQuiverVertex) :=
  (TwoSidedIdeal.span {biserialRel}).asIdeal

/-- The 14-dimensional bound-quiver algebra `R₅ = ℚ Q ⧸ ⟨γ α - γ' β⟩`. -/
abbrev BiserialBoundQuiverAlg : Type :=
  pathAlgebra ℚ BiserialQuiverVertex ⧸ biserialRelIdeal

namespace BiserialBoundQuiverAlg

open BiserialQuiverArrow
private noncomputable abbrev mkQ : pathAlgebra ℚ BiserialQuiverVertex →+* BiserialBoundQuiverAlg :=
  Ideal.Quotient.mk biserialRelIdeal

/-- Image `ē_v` of the vertex idempotent `e_v` in `BiserialBoundQuiverAlg`. -/
noncomputable def vertexIdem (v : BiserialQuiverVertex) : BiserialBoundQuiverAlg :=
  Ideal.Quotient.mk biserialRelIdeal (vertexIdempotent ℚ v)

/-- Definitional unfolding of `Ring.BiserialBoundQuiverAlg.vertexIdem`. -/
lemma vertexIdem_def (v : BiserialQuiverVertex) :
    vertexIdem v = Ideal.Quotient.mk biserialRelIdeal (vertexIdempotent ℚ v) := by rfl

private theorem vertexIdem_eq_mkQ (v : BiserialQuiverVertex) :
    vertexIdem v = mkQ (vertexIdempotent ℚ v) := rfl

/-- The indecomposable projective left ideal `P(v) = R₅ ē_v`. -/
noncomputable abbrev vertexProjective (v : BiserialQuiverVertex) : Ideal BiserialBoundQuiverAlg :=
  Ideal.span {vertexIdem v}

/-- The vertex idempotents `ē_v` form a complete family of orthogonal idempotents in `R₅`. -/
theorem completeOrthogonalIdempotents_vertexIdem :
    CompleteOrthogonalIdempotents vertexIdem :=
  (TauCeti.PathAlgebra.completeOrthogonalIdempotents_vertexIdempotent ℚ BiserialQuiverVertex).map
    (Ideal.Quotient.mk biserialRelIdeal)

/-- Each vertex idempotent `ē_v` in `BiserialBoundQuiverAlg` is idempotent. -/
@[simp]
theorem vertexIdem_mul_self (v : BiserialQuiverVertex) :
    vertexIdem v * vertexIdem v = vertexIdem v :=
  (completeOrthogonalIdempotents_vertexIdem.idem v).eq

private noncomputable def pathCoord (v w : BiserialQuiverVertex) :
    pathAlgebra ℚ BiserialQuiverVertex →ₗ[ℚ] ℚ :=
  liftLinear ℚ fun x ↦ if x.1 = v ∧ x.2.1 = w then 1 else 0

private theorem biserialRelIdeal_le_ker_pathCoord (v w : BiserialQuiverVertex) :
    Submodule.restrictScalars ℚ biserialRelIdeal ≤ LinearMap.ker (pathCoord v w) := by
  intro z hz
  have hz' : z ∈ (TwoSidedIdeal.span {biserialRel} : Set _) := by simpa [biserialRelIdeal] using hz
  refine TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
    (H := (LinearMap.ker (pathCoord v w)).toAddSubgroup) |>.2 ?_ hz'
  intro a x hx b; rw [Set.mem_singleton_iff] at hx; subst hx
  induction a using induction_linear with
  | zero => simp
  | add f g hf hg => change _ = 0 at hf hg ⊢; simp [add_mul, hf, hg]
  | single p c =>
    induction b using induction_linear with
    | zero => simp
    | add f g hf hg => change _ = 0 at hf hg ⊢; simp [mul_add, hf, hg]
    | single q d =>
      change pathCoord v w (single p c * biserialRel * single q d) = 0
      rw [single_eq_smul_ofPath, single_eq_smul_ofPath, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, map_smul, map_smul]
      suffices pathCoord v w (ofPath p * biserialRel * ofPath q) = 0 by simp [this]
      rw [biserialRel, mul_sub, sub_mul, map_sub]
      obtain ⟨pa, pb, pp⟩ := p; obtain ⟨qa, qb, qp⟩ := q
      by_cases hq : qb = .v1
      · subst hq
        by_cases hp : pa = .v3
        · subst hp; simp [pathCoord, ofPath_mul_ofPath_of_comp]
        · rw [mul_assoc, mul_assoc, ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
            ofPath_mul_ofPath_of_not_composable (Ne.symm hp),
            ofPath_mul_ofPath_of_not_composable (Ne.symm hp), sub_self]
      · rw [mul_assoc, mul_assoc, ofPath_mul_ofPath_of_not_composable hq,
          ofPath_mul_ofPath_of_not_composable hq, sub_self]

private noncomputable def coord (v w : BiserialQuiverVertex) :
    BiserialBoundQuiverAlg →ₗ[ℚ] ℚ :=
  Submodule.liftQ (Submodule.restrictScalars ℚ biserialRelIdeal) (pathCoord v w)
    (biserialRelIdeal_le_ker_pathCoord v w)

private theorem coord_mkQ_ofPath (v w : BiserialQuiverVertex)
    (x : TauCeti.Quiver.TotalPath BiserialQuiverVertex) :
    coord v w (mkQ (ofPath x)) = if x.1 = v ∧ x.2.1 = w then 1 else 0 := by
  change (Submodule.restrictScalars ℚ biserialRelIdeal).liftQ (pathCoord v w) _
      (Submodule.Quotient.mk (ofPath x)) = _
  simp [pathCoord]

private def canonicalPath : (v w : BiserialQuiverVertex) → Option (Quiver.Path v w)
  | .v1, .v1 => some .nil
  | .v1, .v2 => some (Quiver.Path.nil.cons alpha)
  | .v1, .v2' => some (Quiver.Path.nil.cons beta)
  | .v1, .v3 => some ((Quiver.Path.nil.cons alpha).cons gamma)
  | .v1, .v4 => some (((Quiver.Path.nil.cons alpha).cons gamma).cons delta)
  | .v2, .v2 => some .nil
  | .v2, .v3 => some (Quiver.Path.nil.cons gamma)
  | .v2, .v4 => some ((Quiver.Path.nil.cons gamma).cons delta)
  | .v2', .v2' => some .nil
  | .v2', .v3 => some (Quiver.Path.nil.cons gamma')
  | .v2', .v4 => some ((Quiver.Path.nil.cons gamma').cons delta)
  | .v3, .v3 => some .nil
  | .v3, .v4 => some (Quiver.Path.nil.cons delta)
  | .v4, .v4 => some .nil
  | _, _ => none

private noncomputable def basisElem (v w : BiserialQuiverVertex) : BiserialBoundQuiverAlg :=
  (canonicalPath v w).elim 0 fun q ↦ mkQ (ofPath ⟨v, w, q⟩)

private theorem basisElem_self (v : BiserialQuiverVertex) : basisElem v v = vertexIdem v := by
  cases v <;> simp [basisElem, canonicalPath, vertexIdem_eq_mkQ, vertexIdempotent_eq_ofPath]

private theorem exists_path_or_basisElem_eq_zero (v w : BiserialQuiverVertex) :
    (∃ q : Quiver.Path v w, basisElem v w = mkQ (ofPath ⟨v, w, q⟩)) ∨ basisElem v w = 0 := by
  cases h : canonicalPath v w with
  | none => exact Or.inr (by simp [basisElem, h])
  | some q => exact Or.inl ⟨q, by simp [basisElem, h]⟩

private def vertexRank : BiserialQuiverVertex → ℕ
  | .v1 => 0 | .v2 => 1 | .v2' => 1 | .v3 => 2 | .v4 => 3

private theorem vertexRank_lt_of_arrow {a b : BiserialQuiverVertex} (e : a ⟶ b) :
    vertexRank a < vertexRank b := by cases e <;> decide

private theorem eq_or_vertexRank_lt_of_path {a b : BiserialQuiverVertex} (p : Quiver.Path a b) :
    a = b ∨ vertexRank a < vertexRank b := by
  induction p with
  | nil => exact Or.inl rfl
  | cons q e ih =>
    exact ih.elim (fun h ↦ Or.inr (h ▸ vertexRank_lt_of_arrow e))
      (fun h ↦ Or.inr (h.trans (vertexRank_lt_of_arrow e)))

private theorem mkQ_beta_gamma' :
    mkQ (ofPath ⟨.v1, .v3, (Quiver.Path.nil.cons beta).cons gamma'⟩) =
      mkQ (ofPath ⟨.v1, .v3, (Quiver.Path.nil.cons alpha).cons gamma⟩) := by
  symm; rw [mkQ, Ideal.Quotient.eq]
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span rfl)

private theorem mkQ_ofPath_eq_basisElem {a b : BiserialQuiverVertex} (p : Quiver.Path a b) :
    mkQ (ofPath ⟨a, b, p⟩) = basisElem a b := by
  rcases p with _ | ⟨p, e₁⟩
  · cases a <;> rfl
  · rcases p with _ | ⟨p, e₂⟩
    · cases e₁ <;> rfl
    · rcases p with _ | ⟨p, e₃⟩
      · cases e₂ <;> cases e₁ <;> first | rfl | exact mkQ_beta_gamma'
      · rcases p with _ | ⟨p, e₄⟩
        · cases e₃ <;> cases e₂ <;> cases e₁
          · rfl
          · rw [← ofArrow_mul_ofPath, map_mul, mkQ_beta_gamma', ← map_mul, ofArrow_mul_ofPath]; rfl
        · exfalso
          have h1 := vertexRank_lt_of_arrow e₄; have h2 := vertexRank_lt_of_arrow e₃
          have h3 := vertexRank_lt_of_arrow e₂; have h4 := vertexRank_lt_of_arrow e₁
          have h5 : vertexRank b ≤ 3 := by cases b <;> decide
          rcases eq_or_vertexRank_lt_of_path p with rfl | hlt <;> omega

private theorem vertexIdem_mul_mul_vertexIdem (v w : BiserialQuiverVertex)
    (x : BiserialBoundQuiverAlg) :
    vertexIdem w * x * vertexIdem v = coord v w x • basisElem v w := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change vertexIdem w * mkQ f * vertexIdem v = coord v w (mkQ f) • basisElem v w
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add, add_mul, map_add, add_smul, hf, hg]
  | single p c =>
    have hmk : mkQ (single p c) = c • mkQ (ofPath p) := by
      rw [single_eq_smul_ofPath]; exact map_smul (Ideal.Quotient.mkₐ ℚ biserialRelIdeal) c _
    rw [hmk, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_smul]; congr 1
    obtain ⟨a, b, q⟩ := p
    by_cases ha : a = v
    · subst ha
      by_cases hb : b = w
      · subst hb; simp only [coord_mkQ_ofPath, and_self, ↓reduceIte, one_smul]
        rw [vertexIdem_eq_mkQ, vertexIdem_eq_mkQ, ← map_mul, ← map_mul,
          vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent, mkQ_ofPath_eq_basisElem]
      · simp only [coord_mkQ_ofPath, hb, and_false, ↓reduceIte, zero_smul]
        rw [vertexIdem_eq_mkQ w, ← map_mul, vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hb),
          map_zero, zero_mul]
    · simp only [coord_mkQ_ofPath, ha, false_and, ↓reduceIte, zero_smul]
      rw [mul_assoc, vertexIdem_eq_mkQ v, ← map_mul,
        ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm ha), map_zero, mul_zero]

private theorem eq_sum_coord_basisElem (x : BiserialBoundQuiverAlg) :
    x = ∑ v : BiserialQuiverVertex, ∑ w : BiserialQuiverVertex, coord v w x • basisElem v w := by
  have h1 := completeOrthogonalIdempotents_vertexIdem.complete
  calc x
    _ = (∑ w, vertexIdem w) * x * (∑ v, vertexIdem v) := by rw [h1, one_mul, mul_one]
    _ = ∑ v, ∑ w, vertexIdem w * x * vertexIdem v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ v, ∑ w, coord v w x • basisElem v w :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
          vertexIdem_mul_mul_vertexIdem v w x

/-- `BiserialBoundQuiverAlg` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensional : FiniteDimensional ℚ BiserialBoundQuiverAlg := by
  let φ : (BiserialQuiverVertex × BiserialQuiverVertex → ℚ) →ₗ[ℚ] BiserialBoundQuiverAlg :=
    { toFun := fun f ↦ ∑ p, f p • basisElem p.1 p.2
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum, mul_smul] }
  refine Module.Finite.of_surjective φ fun x ↦ ⟨fun p ↦ coord p.1 p.2 x, ?_⟩
  change (∑ p : BiserialQuiverVertex × BiserialQuiverVertex,
    coord p.1 p.2 x • basisElem p.1 p.2) = x
  rw [← Finset.univ_product_univ, Finset.sum_product, ← eq_sum_coord_basisElem]

/-- `BiserialBoundQuiverAlg` is a left Artinian ring, being finite-dimensional over `ℚ`. -/
instance instIsArtinianRing : IsArtinianRing BiserialBoundQuiverAlg :=
  isArtinian_of_tower ℚ inferInstance

private theorem coord_vertexIdem_self (v : BiserialQuiverVertex) :
    coord v v (vertexIdem v) = 1 := by
  rw [vertexIdem_eq_mkQ, vertexIdempotent_eq_ofPath, coord_mkQ_ofPath]; simp

/-- Every vertex idempotent `ē_v` of `BiserialBoundQuiverAlg` is primitive. -/
theorem isPrimitiveIdempotent_vertexIdem (v : BiserialQuiverVertex) :
    TauCeti.IsPrimitiveIdempotent (vertexIdem v) := by
  have hidem := completeOrthogonalIdempotents_vertexIdem.idem v
  rw [TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
  refine ⟨hidem, fun h0 ↦ ?_, fun f hf hmul_l hmul_r ↦ ?_⟩
  · have h1 := coord_vertexIdem_self v; rw [h0, map_zero] at h1; exact zero_ne_one h1
  · have hcorner : f = coord v v f • vertexIdem v := by
      have hf_eq : vertexIdem v * f * vertexIdem v = f := by rw [hmul_l, hmul_r]
      simpa [hf_eq, basisElem_self] using vertexIdem_mul_mul_vertexIdem v v f
    set c := coord v v f
    have hff : f * f = (c * c) • vertexIdem v := by
      rw [hcorner, smul_mul_assoc, mul_smul_comm, smul_smul, hidem.eq]
    have hcc : c * c = c := by
      have h1 := congrArg (coord v v) (hf.eq.symm.trans hff)
      simpa [hcorner, map_smul, coord_vertexIdem_self, smul_eq_mul] using h1.symm
    rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, hcc, sub_self] : c * (c - 1) = 0) with hc0 | hc1
    · rw [hcorner, hc0, zero_smul]; exact Or.inl rfl
    · rw [hcorner, sub_eq_zero.mp hc1, one_smul]; exact Or.inr rfl

/-! #### Monomial characterization of left submodules of `P(v)` -/

private theorem basisElem_mul_vertexIdem (v w : BiserialQuiverVertex) :
    basisElem v w * vertexIdem v = basisElem v w := by
  rcases exists_path_or_basisElem_eq_zero v w with ⟨q, hq⟩ | h0
  · rw [hq, vertexIdem_eq_mkQ, ← map_mul, ofPath_mul_vertexIdempotent]
  · rw [h0, zero_mul]

private noncomputable def basisInP (v w : BiserialQuiverVertex) : vertexProjective v :=
  ⟨basisElem v w, Ideal.mem_span_singleton'.mpr ⟨basisElem v w, basisElem_mul_vertexIdem v w⟩⟩

private theorem coe_basisInP (v w : BiserialQuiverVertex) :
    (basisInP v w : BiserialBoundQuiverAlg) = basisElem v w := rfl

private theorem mul_vertexIdem_of_mem_vertexProjective {v : BiserialQuiverVertex}
    (z : vertexProjective v) : z.1 * vertexIdem v = z.1 := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp z.2
  rw [← hr, mul_assoc, (completeOrthogonalIdempotents_vertexIdem.idem v).eq]

private theorem eq_sum_coord_basisInP {v : BiserialQuiverVertex} (z : vertexProjective v) :
    z = ∑ w : BiserialQuiverVertex,
      algebraMap ℚ BiserialBoundQuiverAlg (coord v w z.1) • basisInP v w := by
  apply Subtype.ext
  have h1 := completeOrthogonalIdempotents_vertexIdem.complete
  calc z.1
    _ = (∑ w, vertexIdem w) * z.1 * vertexIdem v := by
        rw [h1, one_mul, mul_vertexIdem_of_mem_vertexProjective z]
    _ = ∑ w, vertexIdem w * z.1 * vertexIdem v := by rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ w, coord v w z.1 • basisElem v w :=
        Finset.sum_congr rfl fun w _ ↦ vertexIdem_mul_mul_vertexIdem v w z.1
    _ = (∑ w, algebraMap ℚ BiserialBoundQuiverAlg (coord v w z.1) • basisInP v w).1 := by
        rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        change coord v w z.1 • basisElem v w =
          algebraMap ℚ BiserialBoundQuiverAlg (coord v w z.1) * basisElem v w
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private theorem basisInP_mem_of_coord_ne_zero {v w : BiserialQuiverVertex}
    {N : Submodule BiserialBoundQuiverAlg (vertexProjective v)} {z : vertexProjective v}
    (hz : z ∈ N) (hc : coord v w z.1 ≠ 0) : basisInP v w ∈ N := by
  let r := algebraMap ℚ BiserialBoundQuiverAlg (coord v w z.1)⁻¹
  have hact : (r * vertexIdem w) • z = basisInP v w := Subtype.ext (by
    calc (r * vertexIdem w) * z.1
      _ = r * (vertexIdem w * z.1 * vertexIdem v) := by
          rw [mul_assoc, mul_assoc, mul_vertexIdem_of_mem_vertexProjective z]
      _ = basisElem v w := by
          dsimp [r]; rw [vertexIdem_mul_mul_vertexIdem, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, inv_smul_smul₀ hc])
  exact hact ▸ N.smul_mem _ hz

private theorem submodule_le_iff_basisInP_mem {v : BiserialQuiverVertex}
    (N₁ N₂ : Submodule BiserialBoundQuiverAlg (vertexProjective v)) :
    N₁ ≤ N₂ ↔ ∀ w : BiserialQuiverVertex, basisInP v w ∈ N₁ → basisInP v w ∈ N₂ := by
  refine ⟨fun h w hw ↦ h hw, fun h z hz ↦ ?_⟩
  rw [eq_sum_coord_basisInP z]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  by_cases hc : coord v w z.1 = 0
  · have h0 : (0 : BiserialBoundQuiverAlg) • basisInP v w = 0 := Subtype.ext (zero_mul _)
    rw [hc, map_zero, h0]; exact N₂.zero_mem
  · exact N₂.smul_mem _ (h w (basisInP_mem_of_coord_ne_zero hz hc))

private theorem arrow_smul_basisInP (v : BiserialQuiverVertex) {u w : BiserialQuiverVertex}
    (e : u ⟶ w) (hne : (canonicalPath v u).isSome = true) :
    mkQ (ofArrow e) • basisInP v u = basisInP v w := by
  cases hp : canonicalPath v u with
  | none => rw [hp] at hne; cases hne
  | some p =>
    exact Subtype.ext (by
      change mkQ (ofArrow e) * basisElem v u = basisElem v w
      rw [basisElem, hp, Option.elim_some, ← map_mul, ofArrow_mul_ofPath, mkQ_ofPath_eq_basisElem])

private theorem isUniserial_of_chain3 (v : BiserialQuiverVertex)
    (U : Submodule BiserialBoundQuiverAlg (vertexProjective v)) (u₁ u₂ u₃ : BiserialQuiverVertex)
    (hout : ∀ {K : Submodule BiserialBoundQuiverAlg (vertexProjective v)}, K ≤ U →
      ∀ w, w ≠ u₁ → w ≠ u₂ → w ≠ u₃ → basisInP v w ∈ K → basisInP v w = 0)
    (h12 : ∀ {K : Submodule BiserialBoundQuiverAlg (vertexProjective v)},
      basisInP v u₁ ∈ K → basisInP v u₂ ∈ K)
    (h23 : ∀ {K : Submodule BiserialBoundQuiverAlg (vertexProjective v)},
      basisInP v u₂ ∈ K → basisInP v u₃ ∈ K) :
    Module.IsUniserial BiserialBoundQuiverAlg ↥U := by
  refine ⟨fun N₁ N₂ ↦ ?_⟩
  let A := N₁.map U.subtype; let B := N₂.map U.subtype
  have hAB {X Y : Submodule BiserialBoundQuiverAlg (vertexProjective v)} (hXU : X ≤ U)
      (h1 : basisInP v u₁ ∈ X → basisInP v u₁ ∈ Y) (h2 : basisInP v u₂ ∈ X → basisInP v u₂ ∈ Y)
      (h3 : basisInP v u₃ ∈ X → basisInP v u₃ ∈ Y) : X ≤ Y :=
    (submodule_le_iff_basisInP_mem X Y).mpr fun w hw ↦ by
      by_cases hw1 : w = u₁; · exact hw1 ▸ h1 (hw1 ▸ hw)
      by_cases hw2 : w = u₂; · exact hw2 ▸ h2 (hw2 ▸ hw)
      by_cases hw3 : w = u₃; · exact hw3 ▸ h3 (hw3 ▸ hw)
      exact hout hXU w hw1 hw2 hw3 hw ▸ Y.zero_mem
  refine (?_ : A ≤ B ∨ B ≤ A).imp
    (fun h x hx ↦ by obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩; exact Subtype.val_injective hyx ▸ hy)
    (fun h x hx ↦ by obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩; exact Subtype.val_injective hyx ▸ hy)
  by_cases h1B : basisInP v u₁ ∈ B
  · exact Or.inl (hAB (Submodule.map_subtype_le U N₁) (fun _ ↦ h1B)
      (fun _ ↦ h12 h1B) (fun _ ↦ h23 (h12 h1B)))
  by_cases h1A : basisInP v u₁ ∈ A
  · exact Or.inr (hAB (Submodule.map_subtype_le U N₂) (fun _ ↦ h1A)
      (fun _ ↦ h12 h1A) (fun _ ↦ h23 (h12 h1A)))
  by_cases h2B : basisInP v u₂ ∈ B
  · exact Or.inl (hAB (Submodule.map_subtype_le U N₁) (absurd · h1A)
      (fun _ ↦ h2B) (fun _ ↦ h23 h2B))
  by_cases h2A : basisInP v u₂ ∈ A
  · exact Or.inr (hAB (Submodule.map_subtype_le U N₂) (absurd · h1B)
      (fun _ ↦ h2A) (fun _ ↦ h23 h2A))
  by_cases h3B : basisInP v u₃ ∈ B
  · exact Or.inl (hAB (Submodule.map_subtype_le U N₁) (absurd · h1A) (absurd · h2A) (fun _ ↦ h3B))
  exact Or.inr (hAB (Submodule.map_subtype_le U N₂) (absurd · h1B) (absurd · h2B) (absurd · h3B))

private theorem isUniserial_vertexProjective_of_ne_v1 {v : BiserialQuiverVertex} (hv : v ≠ .v1) :
    Module.IsUniserial BiserialBoundQuiverAlg (vertexProjective v) := by
  rw [← Submodule.isUniserial_top_iff]
  cases v with
  | v1 => exact absurd rfl hv
  | v4 =>
    exact isUniserial_of_chain3 .v4 ⊤ .v4 .v4 .v4
      (fun _ w h4 _ _ _ ↦ Subtype.ext (by cases w <;> simp at h4 <;> rfl)) id id
  | v3 =>
    exact isUniserial_of_chain3 .v3 ⊤ .v3 .v3 .v4
      (fun _ w h3 _ h4 _ ↦ Subtype.ext (by cases w <;> simp at h3 h4 <;> rfl)) id
      fun h ↦ arrow_smul_basisInP .v3 delta rfl ▸ Submodule.smul_mem _ _ h
  | v2 =>
    exact isUniserial_of_chain3 .v2 ⊤ .v2 .v3 .v4
      (fun _ w h2 h3 h4 _ ↦ Subtype.ext (by cases w <;> simp at h2 h3 h4 <;> rfl))
      (fun h ↦ arrow_smul_basisInP .v2 gamma rfl ▸ Submodule.smul_mem _ _ h)
      fun h ↦ arrow_smul_basisInP .v2 delta rfl ▸ Submodule.smul_mem _ _ h
  | v2' =>
    exact isUniserial_of_chain3 .v2' ⊤ .v2' .v3 .v4
      (fun _ w h2 h3 h4 _ ↦ Subtype.ext (by cases w <;> simp at h2 h3 h4 <;> rfl))
      (fun h ↦ arrow_smul_basisInP .v2' gamma' rfl ▸ Submodule.smul_mem _ _ h)
      fun h ↦ arrow_smul_basisInP .v2' delta rfl ▸ Submodule.smul_mem _ _ h

/-! #### Structure of `P(1)` (`isBiserial` and `¬ isSpecialMultiserial`) -/

private theorem coord_v1_basisElem (w u : BiserialQuiverVertex) :
    coord .v1 u (basisElem .v1 w) = if w = u then 1 else 0 := by
  cases w <;> simp [basisElem, canonicalPath, coord_mkQ_ofPath]

private theorem coord_mul_basisElem_eq_zero {v' v w u : BiserialQuiverVertex}
    (h : v ≠ v' ∨ (w ≠ u ∧ vertexRank u ≤ vertexRank w)) (r : BiserialBoundQuiverAlg) :
    coord v' u (r * basisElem v w) = 0 := by
  rcases exists_path_or_basisElem_eq_zero v w with ⟨q, hq⟩ | h0
  · rw [hq]
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change coord v' u (mkQ f * mkQ (ofPath ⟨v, w, q⟩)) = 0
    induction f using induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_zero]
    | single p c =>
      obtain ⟨pa, pb, pp⟩ := p
      have hmk : mkQ (single ⟨pa, pb, pp⟩ c) = c • mkQ (ofPath ⟨pa, pb, pp⟩) := by
        rw [single_eq_smul_ofPath]; exact map_smul (Ideal.Quotient.mkₐ ℚ biserialRelIdeal) c _
      rw [hmk, smul_mul_assoc, map_smul]
      suffices coord v' u (mkQ (ofPath ⟨pa, pb, pp⟩) * mkQ (ofPath ⟨v, w, q⟩)) = 0 by
        rw [this, smul_zero]
      by_cases hpa : w = pa
      · subst hpa; rw [← map_mul, ofPath_mul_ofPath_of_comp, coord_mkQ_ofPath]
        rcases h with hvv | ⟨hwu, hrank⟩
        · simp [hvv]
        · have hpbu : pb ≠ u := fun heq ↦ by
            subst heq
            exact (eq_or_vertexRank_lt_of_path pp).elim hwu (by omega)
          simp [hpbu]
      · rw [← map_mul, ofPath_mul_ofPath_of_not_composable hpa, map_zero, map_zero]
  · rw [h0, mul_zero, map_zero]

private theorem coord_v1_v1_mul_eq_zero_of_eq_zero (r x : BiserialBoundQuiverAlg)
    (hx : coord .v1 .v1 x = 0) : coord .v1 .v1 (r * x) = 0 := by
  rw [eq_sum_coord_basisElem x, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [mul_smul_comm, map_smul]
  by_cases hv : v = .v1
  · subst hv
    by_cases hw : w = .v1
    · rw [hw, hx, zero_smul]
    · rw [coord_mul_basisElem_eq_zero (Or.inr ⟨hw, by simp [vertexRank]⟩) r, smul_zero]
  · rw [coord_mul_basisElem_eq_zero (Or.inl hv) r, smul_zero]

private noncomputable def radP1 : Submodule BiserialBoundQuiverAlg (vertexProjective .v1) where
  carrier := {z | coord .v1 .v1 z.1 = 0}
  add_mem' {a b} ha hb := by change coord .v1 .v1 (a.1 + b.1) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' r {z} hz := coord_v1_v1_mul_eq_zero_of_eq_zero r z.1 hz

private theorem eq_top_of_not_le_radP1
    {N : Submodule BiserialBoundQuiverAlg (vertexProjective .v1)} (hN : ¬ N ≤ radP1) :
    N = ⊤ := by
  obtain ⟨z, hzN, hzrad⟩ : ∃ z ∈ N, z ∉ radP1 := by by_contra! h; exact hN h
  have hgen : basisInP .v1 .v1 ∈ N := basisInP_mem_of_coord_ne_zero hzN hzrad
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy : y = y.1 • basisInP .v1 .v1 := Subtype.ext (by
    change y.1 = y.1 * basisElem .v1 .v1
    rw [basisElem_self, mul_vertexIdem_of_mem_vertexProjective y])
  exact hy ▸ N.smul_mem y.1 hgen

private theorem jacobson_vertexProjective_v1 :
    Module.jacobson BiserialBoundQuiverAlg (vertexProjective .v1) = radP1 := by
  have hcoatom : IsCoatom radP1 := by
    refine ⟨fun htop ↦ ?_, fun K hK ↦ eq_top_of_not_le_radP1 (not_le_of_gt hK)⟩
    have h1 : coord .v1 .v1 (basisElem .v1 .v1) = 0 :=
      show basisInP .v1 .v1 ∈ radP1 from htop ▸ Submodule.mem_top
    rw [basisElem_self, coord_vertexIdem_self] at h1; exact one_ne_zero h1
  change sInf {K | IsCoatom K} = radP1
  refine le_antisymm (sInf_le hcoatom) (le_sInf fun K hK ↦ ?_)
  have hle : K ≤ radP1 := by by_contra hnotle; exact hK.1 (eq_top_of_not_le_radP1 hnotle)
  exact (eq_or_lt_of_le hle).elim (fun h ↦ h.ge) fun hlt ↦ absurd (hK.2 _ hlt) hcoatom.1

private noncomputable abbrev branchAlpha :
    Submodule BiserialBoundQuiverAlg (vertexProjective .v1) :=
  Submodule.span BiserialBoundQuiverAlg {basisInP .v1 .v2}

private noncomputable abbrev branchBeta :
    Submodule BiserialBoundQuiverAlg (vertexProjective .v1) :=
  Submodule.span BiserialBoundQuiverAlg {basisInP .v1 .v2'}

private theorem mem_span_branch {w₀ : BiserialQuiverVertex} (e : w₀ ⟶ .v3) :
    basisInP .v1 .v3 ∈ Submodule.span BiserialBoundQuiverAlg {basisInP .v1 w₀} ∧
      basisInP .v1 .v4 ∈ Submodule.span BiserialBoundQuiverAlg {basisInP .v1 w₀} := by
  have he : (canonicalPath .v1 w₀).isSome = true := by cases e <;> rfl
  have h3 : basisInP .v1 .v3 ∈ Submodule.span BiserialBoundQuiverAlg {basisInP .v1 w₀} :=
    arrow_smul_basisInP .v1 e he ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact ⟨h3, arrow_smul_basisInP .v1 delta rfl ▸ Submodule.smul_mem _ _ h3⟩

private theorem span_basisInP_coords {w₀ u : BiserialQuiverVertex}
    (hw₀ : w₀ ≠ .v1) (hwu : w₀ ≠ u) (hu : u = .v2 ∨ u = .v2')
    {z : vertexProjective .v1}
    (hz : z ∈ Submodule.span BiserialBoundQuiverAlg {basisInP .v1 w₀}) :
    coord .v1 .v1 z.1 = 0 ∧ coord .v1 u z.1 = 0 := by
  refine Submodule.span_induction (p := fun y _ ↦ coord .v1 .v1 y.1 = 0 ∧ coord .v1 u y.1 = 0)
    (fun y hy ↦ ?_) ⟨map_zero _, map_zero _⟩
    (fun a b _ _ ha hb ↦ ⟨by change coord .v1 .v1 (a.1 + b.1) = 0; simp [ha.1, hb.1],
      by change coord .v1 u (a.1 + b.1) = 0; simp [ha.2, hb.2]⟩)
    (fun r a _ ha ↦ ⟨coord_v1_v1_mul_eq_zero_of_eq_zero r a.1 ha.1, ?_⟩) hz
  · rw [Set.mem_singleton_iff] at hy; subst hy; simp [coe_basisInP, coord_v1_basisElem, hw₀, hwu]
  · change coord .v1 u (r * a.1) = 0
    rw [eq_sum_coord_basisInP a, Submodule.coe_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hmul : r * (algebraMap ℚ BiserialBoundQuiverAlg (coord .v1 w a.1) • basisInP .v1 w).1 =
        coord .v1 w a.1 • (r * basisElem .v1 w) := by
      change r * (algebraMap ℚ BiserialBoundQuiverAlg (coord .v1 w a.1) * basisElem .v1 w) = _
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
    rw [hmul, map_smul]
    by_cases hw1 : w = .v1
    · rw [hw1, ha.1, zero_smul]
    · by_cases hwu' : w = u
      · rw [hwu', ha.2, zero_smul]
      · have hrank : vertexRank u ≤ vertexRank w := by
          rcases hu with rfl | rfl <;> cases w <;> simp [vertexRank] at hw1 ⊢
        rw [coord_mul_basisElem_eq_zero (Or.inr ⟨hwu', hrank⟩) r, smul_zero]

private theorem isUniserial_span_branch {w₀ : BiserialQuiverVertex} (e : w₀ ⟶ .v3) :
    Module.IsUniserial BiserialBoundQuiverAlg
      ↥(Submodule.span BiserialBoundQuiverAlg {basisInP .v1 w₀}) := by
  have he : (canonicalPath .v1 w₀).isSome = true := by cases e <;> rfl
  refine isUniserial_of_chain3 .v1 _ w₀ .v3 .v4 (fun hKU w h1 h3 h4 hmem ↦ False.elim ?_)
    (fun h ↦ arrow_smul_basisInP .v1 e he ▸ Submodule.smul_mem _ _ h)
    fun h ↦ arrow_smul_basisInP .v1 delta rfl ▸ Submodule.smul_mem _ _ h
  cases e
  · have hc := span_basisInP_coords (by decide) (by decide) (Or.inr rfl) (hKU hmem)
    cases w <;> simp_all [coe_basisInP, coord_v1_basisElem]
  · have hc := span_basisInP_coords (by decide) (by decide) (Or.inl rfl) (hKU hmem)
    cases w <;> simp_all [coe_basisInP, coord_v1_basisElem]

private theorem branchAlpha_sup_branchBeta : branchAlpha ⊔ branchBeta = radP1 := by
  refine le_antisymm (sup_le
    (fun _ hz ↦ (span_basisInP_coords (by decide) (by decide) (Or.inr rfl) hz).1)
    (fun _ hz ↦ (span_basisInP_coords (by decide) (by decide) (Or.inl rfl) hz).1)) ?_
  rw [submodule_le_iff_basisInP_mem]; intro w hw
  obtain ⟨hu3, hu4⟩ := mem_span_branch gamma
  cases w with
  | v1 => exact absurd hw (by simp [radP1, coe_basisInP, coord_v1_basisElem])
  | v2 => exact Submodule.mem_sup_left (Submodule.subset_span rfl)
  | v2' => exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  | v3 => exact Submodule.mem_sup_left hu3
  | v4 => exact Submodule.mem_sup_left hu4

/-- The indecomposable projective `P(1)` of `BiserialBoundQuiverAlg` is biserial. -/
theorem isBiserial_vertexProjective_v1 :
    Module.IsBiserial BiserialBoundQuiverAlg (vertexProjective .v1) :=
  ⟨branchAlpha, branchBeta, isUniserial_span_branch gamma, isUniserial_span_branch gamma',
    branchAlpha_sup_branchBeta.trans jacobson_vertexProjective_v1.symm⟩

/-- `BiserialBoundQuiverAlg` is left biserial. -/
instance instIsLeftBiserial : Ring.IsLeftBiserial BiserialBoundQuiverAlg := by
  refine Ring.IsLeftBiserial.of_fintype vertexIdem completeOrthogonalIdempotents_vertexIdem
    isPrimitiveIdempotent_vertexIdem fun v ↦ ?_
  by_cases hv : v = .v1
  · exact hv ▸ isBiserial_vertexProjective_v1
  · have := isUniserial_vertexProjective_of_ne_v1 hv; infer_instance

private theorem exists_mem_of_iSup_eq_radP1 {m : ℕ}
    {V : Fin m → Submodule BiserialBoundQuiverAlg (vertexProjective .v1)}
    (hrad : (⨆ i, V i) = radP1) (w₀ : BiserialQuiverVertex) (hw₀ : w₀ ≠ .v1)
    (B : Submodule BiserialBoundQuiverAlg (vertexProjective .v1))
    (hB : ∀ w, w ≠ .v1 → w ≠ w₀ → basisInP .v1 w ∈ B) (hnot : basisInP .v1 w₀ ∉ B) :
    ∃ i, basisInP .v1 w₀ ∈ V i := by
  by_contra! hall
  have hle : (⨆ i, V i) ≤ B := iSup_le fun i ↦ by
    have hVi : V i ≤ radP1 := le_iSup V i |>.trans hrad.le
    refine (submodule_le_iff_basisInP_mem (V i) B).mpr fun w hw ↦ ?_
    by_cases hw1 : w = .v1
    · subst hw1; exact absurd (hVi hw) (by simp [radP1, coe_basisInP, coord_v1_basisElem])
    · exact if hww : w = w₀ then absurd (hww ▸ hw) (hall i) else hB w hw1 hww
  rw [hrad] at hle
  exact hnot (hle (by simp [radP1, coe_basisInP, coord_v1_basisElem, hw₀]))

/-- The projective `P(1)` of `BiserialBoundQuiverAlg` is not special multiserial. -/
theorem not_isSpecialMultiserial_vertexProjective_v1 :
    ¬ Module.IsSpecialMultiserial BiserialBoundQuiverAlg (vertexProjective .v1) := by
  rintro ⟨m, V, huni, hsup, hspec⟩
  have hrad : (⨆ i, V i) = radP1 := hsup.trans jacobson_vertexProjective_v1
  obtain ⟨hu3A, hu4A⟩ := mem_span_branch gamma
  obtain ⟨hu3B, hu4B⟩ := mem_span_branch gamma'
  have hno2B : basisInP .v1 .v2 ∉ branchBeta := fun h ↦ by
    simpa [coe_basisInP, coord_v1_basisElem] using
      (span_basisInP_coords (by decide) (by decide) (Or.inl rfl) h).2
  have hno2'A : basisInP .v1 .v2' ∉ branchAlpha := fun h ↦ by
    simpa [coe_basisInP, coord_v1_basisElem] using
      (span_basisInP_coords (by decide) (by decide) (Or.inr rfl) h).2
  obtain ⟨i, hi⟩ := exists_mem_of_iSup_eq_radP1 hrad .v2 (by decide) branchBeta
    (fun w hw1 hw2 ↦ by
      cases w <;> simp at hw1 hw2; exacts [Submodule.subset_span rfl, hu3B, hu4B]) hno2B
  obtain ⟨j, hj⟩ := exists_mem_of_iSup_eq_radP1 hrad .v2' (by decide) branchAlpha
    (fun w hw1 hw2' ↦ by
      cases w <;> simp at hw1 hw2'; exacts [Submodule.subset_span rfl, hu3A, hu4A]) hno2'A
  have hU_le : branchAlpha ≤ V i := (Submodule.span_singleton_le_iff_mem _ _).mpr hi
  have hU'_le : branchBeta ≤ V j := (Submodule.span_singleton_le_iff_mem _ _).mpr hj
  have hij : i ≠ j := fun heq ↦ by
    subst heq
    rcases (huni i).le_total (branchAlpha.comap (V i).subtype)
      (branchBeta.comap (V i).subtype) with hle | hle
    · exact hno2B (@hle ⟨basisInP .v1 .v2, hi⟩ (Submodule.subset_span rfl))
    · exact hno2'A (@hle ⟨basisInP .v1 .v2', hj⟩ (Submodule.subset_span rfl))
  have hu4_ne : basisInP .v1 .v4 ≠ 0 := fun h0 ↦ by
    simpa [coe_basisInP, coord_v1_basisElem] using
      congrArg (fun z : vertexProjective .v1 ↦ coord .v1 .v4 z.1) h0
  rcases hspec i j hij with hbot | hsimple
  · exact hu4_ne ((Submodule.mem_bot BiserialBoundQuiverAlg).mp (hbot ▸ ⟨hU_le hu4A, hU'_le hu4B⟩))
  · let W : Submodule BiserialBoundQuiverAlg ↥(V i ⊓ V j) :=
      Submodule.span BiserialBoundQuiverAlg {⟨basisInP .v1 .v4, hU_le hu4A, hU'_le hu4B⟩}
    rcases hsimple.eq_bot_or_eq_top W with hWbot | hWtop
    · have h4W : (⟨basisInP .v1 .v4, hU_le hu4A, hU'_le hu4B⟩ : ↥(V i ⊓ V j)) ∈ W :=
        Submodule.subset_span rfl
      rw [hWbot, Submodule.mem_bot] at h4W; exact hu4_ne (congrArg Subtype.val h4W)
    · have h3W : (⟨basisInP .v1 .v3, hU_le hu3A, hU'_le hu3B⟩ : ↥(V i ⊓ V j)) ∈ W := by
        rw [hWtop]; exact Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h3W
      have hc := congrArg (coord .v1 .v3) (congrArg (fun z : ↥(V i ⊓ V j) ↦ z.1.1) hr)
      change coord .v1 .v3 (r * basisElem .v1 .v4) = coord .v1 .v3 (basisElem .v1 .v3) at hc
      rw [coord_mul_basisElem_eq_zero (Or.inr ⟨by decide, by decide⟩) r, coord_v1_basisElem] at hc
      exact zero_ne_one hc

/-- `P(1)` is not special biserial either. -/
theorem not_isSpecialBiserial_vertexProjective_v1 :
    ¬ Module.IsSpecialBiserial BiserialBoundQuiverAlg (vertexProjective .v1) := fun h ↦
  not_isSpecialMultiserial_vertexProjective_v1 h.isSpecialMultiserial

/-- `BiserialBoundQuiverAlg` is not left special multiserial. -/
theorem not_isLeftSpecialMultiserial :
    ¬ Ring.IsLeftSpecialMultiserial BiserialBoundQuiverAlg := by
  rw [Ring.isLeftSpecialMultiserial_iff_of_complete_primitive
    completeOrthogonalIdempotents_vertexIdem isPrimitiveIdempotent_vertexIdem]
  exact fun hall ↦ not_isSpecialMultiserial_vertexProjective_v1 (hall .v1)

/-- `BiserialBoundQuiverAlg` is not left special biserial. -/
theorem not_isLeftSpecialBiserial :
    ¬ Ring.IsLeftSpecialBiserial BiserialBoundQuiverAlg := fun h ↦
  not_isLeftSpecialMultiserial h.isLeftSpecialMultiserial

end BiserialBoundQuiverAlg

end BoundQuiverWitness
end Ring
