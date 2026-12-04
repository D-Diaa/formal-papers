module

public import PaperLib.RingTheory.FinitisticDimension.NilpotentLift
public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.Ideal

import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Positive `Tor` Vanishing and Regularity for Idealizations `H ⋉ (H ⧸ sH)`

This module establishes the three structural short exact sequences for the idealization
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})` of a commutative ring `H` along a regular element `s`,
and proves the positive `Tor` vanishing and `s`-regularity assertions for modules of finite flat
dimension over `E`:

1. For every `E`-module `M : ModuleCat.{u} E` of finite flat dimension, `Tor_i^E(H, M) = 0` and
   `Tor_i^E(J, M) = 0` for all `i ≥ 1`, where `J = TrivSqZeroExt.kerIdeal H (H ⧸ Ideal.span {s})`
   and `H` is inflated along `TrivSqZeroExt.fstHom`.
2. Universe-polymorphically for any `E`-module `M : Type v` (with `[Small.{v} H]`) of finite flat
   dimension, the multiplication map `J ⊗[E] M → E ⊗[E] M` is injective and `s` acts regularly on
   the quotient `M ⧸ J • ⊤` (viewed as an `H`-module via `inl : H →+* E`, equivalently via
   `TrivSqZeroExt.quotientKerIdealRingEquiv`).

## Main declarations

* `TrivSqZeroExt.isZero_Tor_quotient_and_kerIdeal`: positive `Tor` vanishing `Tor_i^E(H, M) = 0`
  and `Tor_i^E(J, M) = 0` (`i ≥ 1`) for `M : ModuleCat.{u} E` of finite flat dimension.
* `TrivSqZeroExt.kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top`:
  universe-polymorphic injectivity of `J.subtype.rTensor M` and `s`-regularity of `M ⧸ J • ⊤`.
* `TrivSqZeroExt.isSMulRegular_quotient_kerIdeal_of_flatDimension_ne_top`: `s`-regularity of
  `M ⧸ J • ⊤` for any `E`-module `M : Type v` of finite flat dimension.
-/

@[expose] public section

universe v u

open CategoryTheory Limits MonoidalCategory LinearMap Submodule TensorProduct

namespace TrivSqZeroExt

open PaperLib.TrivSqZeroExt (quotientKerIdealRingEquiv mem_kerIdeal_iff inr_mem_kerIdeal)

/-! ### Structural short exact sequences of `E = H ⋉ (H ⧸ sH)` -/

section IdealizationSetup

/-- `H` as a module over `TrivSqZeroExt H (H ⧸ Ideal.span {s})` via inflation along
`fstHom : E →+* H`. -/
@[instance_reducible]
private def inflatedHModule (H : Type u) [CommRing H] (s : H) :
    Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) H :=
  Module.compHom H (fstHom H H (H ⧸ Ideal.span {s})).toRingHom

/-- The first short exact sequence `0 → J → E → H → 0` of `E`-modules, where
`J = kerIdeal H (H ⧸ Ideal.span {s})`. -/
private theorem shortExact_kerIdeal_to_quotient (H : Type u) [CommRing H] (s : H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module E H := inflatedHModule H s
    let f : ModuleCat.of E J ⟶ ModuleCat.of E E := ModuleCat.ofHom J.subtype
    let g : ModuleCat.of E E ⟶ ModuleCat.of E H :=
      ModuleCat.ofHom
        { toFun := fun x ↦ x.fst
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    ∃ hfg : f ≫ g = 0, (ShortComplex.mk f g hfg).ShortExact := by
  intro E J _ f g
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.2
  refine ⟨hfg, ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype J) ?_⟩
  · intro x
    simp only [Set.mem_range, f, g, ModuleCat.hom_ofHom, Submodule.coe_subtype]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  · intro h
    exact ⟨inl h, rfl⟩

/-- The second short exact sequence `0 → H × J → E → J → 0` of `E`-modules (for
`s ∈ nonZeroDivisors H`), where `E → J` is multiplication by `inr 1` and its kernel `sH × J` is
identified with `H × J` as an `E`-module since `s` kills `J`. -/
private theorem shortExact_prod_to_kerIdeal {H : Type u} [CommRing H] {s : H}
    (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module E H := inflatedHModule H s
    let f : ModuleCat.of E (H × J) ⟶ ModuleCat.of E E :=
      ModuleCat.ofHom
        { toFun := fun p ↦ inl (p.1 * s) + p.2.1
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, add_mul, inl_add, Submodule.coe_add]
            abel
          map_smul' := fun e p ↦ by
            change inl ((e.fst * p.1) * s) + (e * p.2.1) = e * (inl (p.1 * s) + p.2.1)
            rw [mul_add]
            congr 1
            apply TrivSqZeroExt.ext
            · rw [fst_inl, fst_mul, fst_inl, mul_assoc]
            · rw [snd_inl, snd_mul, snd_inl, fst_inl, smul_zero, zero_add, op_smul_eq_smul]
              obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective e.snd
              rw [← hr]
              change 0 = Ideal.Quotient.mk (Ideal.span {s}) ((p.1 * s) * r)
              exact (Ideal.Quotient.eq_zero_iff_mem.mpr
                (Ideal.mem_span_singleton.mpr ⟨p.1 * r, by ring⟩)).symm }
    let g : ModuleCat.of E E ⟶ ModuleCat.of E J :=
      ModuleCat.ofHom
        { toFun := fun e ↦ ⟨e * inr (1 : H ⧸ Ideal.span {s}), by
            rw [mem_kerIdeal_iff, fst_mul, fst_inr, mul_zero]⟩
          map_add' := fun a b ↦ Subtype.ext (add_mul a b _)
          map_smul' := fun a b ↦ Subtype.ext (mul_assoc a b _) }
    ∃ hfg : f ≫ g = 0, (ShortComplex.mk f g hfg).ShortExact := by
  intro E J _ f g
  have hmul : ∀ e : E, e * inr (1 : H ⧸ Ideal.span {s}) =
      inr (Ideal.Quotient.mk (Ideal.span {s}) e.fst) := fun e ↦ by
    apply TrivSqZeroExt.ext
    · rw [fst_mul, fst_inr, fst_inr, mul_zero]
    · rw [snd_mul, snd_inr, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero]
      change e.fst • (1 : H ⧸ Ideal.span {s}) = Ideal.Quotient.mk (Ideal.span {s}) e.fst
      rw [Algebra.smul_def, mul_one]
      rfl
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change (inl (p.1 * s) + p.2.1) * inr (1 : H ⧸ Ideal.span {s}) = 0
    rw [hmul]
    have hfst : (inl (p.1 * s) + p.2.1).fst = p.1 * s := by
      rw [fst_add, fst_inl, mem_kerIdeal_iff.mp p.2.2, add_zero]
    rw [hfst]
    have h0 : Ideal.Quotient.mk (Ideal.span {s}) (p.1 * s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨p.1, (mul_comm s p.1).symm⟩)
    rw [h0, inr_zero]
  refine ⟨hfg, ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_⟩
  · intro e
    simp only [Set.mem_range, f, g, ModuleCat.hom_ofHom]
    constructor
    · intro he
      have h0 : Ideal.Quotient.mk (Ideal.span {s}) e.fst = 0 := by
        have h1 : e * inr (1 : H ⧸ Ideal.span {s}) = 0 := congrArg Subtype.val he
        rw [hmul] at h1
        exact inr_injective (h1.trans (inr_zero H).symm)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      refine ⟨(r, ⟨inr e.snd, inr_mem_kerIdeal _⟩), ?_⟩
      apply TrivSqZeroExt.ext
      · change (inl (r * s) + inr e.snd).fst = e.fst
        rw [fst_add, fst_inl, fst_inr, add_zero, hr, mul_comm]
      · change (inl (r * s) + inr e.snd).snd = e.snd
        rw [snd_add, snd_inl, snd_inr, zero_add]
    · rintro ⟨p, rfl⟩
      apply Subtype.ext
      change (inl (p.1 * s) + p.2.1) * inr (1 : H ⧸ Ideal.span {s}) = 0
      rw [hmul]
      have hfst : (inl (p.1 * s) + p.2.1).fst = p.1 * s := by
        rw [fst_add, fst_inl, mem_kerIdeal_iff.mp p.2.2, add_zero]
      rw [hfst, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨p.1, (mul_comm s p.1).symm⟩), inr_zero]
  · intro p q hpq
    have hfst : p.1 * s = q.1 * s := by
      have h1 : (inl (p.1 * s) + p.2.1).fst = (inl (q.1 * s) + q.2.1).fst := congrArg fst hpq
      rwa [fst_add, fst_add, fst_inl, fst_inl, mem_kerIdeal_iff.mp p.2.2,
        mem_kerIdeal_iff.mp q.2.2, add_zero, add_zero] at h1
    have hp1 : p.1 = q.1 := by
      have hdiff : (p.1 - q.1) * s = 0 := by rw [sub_mul, sub_eq_zero.mpr hfst]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).2 (p.1 - q.1) hdiff)
    have hsnd : p.2.1.snd = q.2.1.snd := by
      have h2 : (inl (p.1 * s) + p.2.1).snd = (inl (q.1 * s) + q.2.1).snd := congrArg snd hpq
      rwa [snd_add, snd_add, snd_inl, snd_inl, zero_add, zero_add] at h2
    refine Prod.ext hp1 (Subtype.ext ?_)
    apply TrivSqZeroExt.ext
    · rw [mem_kerIdeal_iff.mp p.2.2, mem_kerIdeal_iff.mp q.2.2]
    · exact hsnd
  · intro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.snd
    refine ⟨inl r, Subtype.ext ?_⟩
    change inl r * inr (1 : H ⧸ Ideal.span {s}) = x
    rw [hmul, fst_inl, hr]
    apply TrivSqZeroExt.ext
    · rw [fst_inr, mem_kerIdeal_iff.mp hx]
    · rw [snd_inr]

/-- The third short exact sequence `0 → H →^{· s} H → J → 0` of `E`-modules (for
`s ∈ nonZeroDivisors H`). -/
private theorem shortExact_mul_s_to_kerIdeal {H : Type u} [CommRing H] {s : H}
    (hs : s ∈ nonZeroDivisors H) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module E H := inflatedHModule H s
    let f : ModuleCat.of E H ⟶ ModuleCat.of E H :=
      ModuleCat.ofHom
        { toFun := fun h ↦ s * h
          map_add' := fun a b ↦ mul_add s a b
          map_smul' := fun e h ↦ by
            change s * (e.fst * h) = e.fst * (s * h)
            ring }
    let g : ModuleCat.of E H ⟶ ModuleCat.of E J :=
      ModuleCat.ofHom
        { toFun := fun h ↦ ⟨inr (Ideal.Quotient.mk (Ideal.span {s}) h), inr_mem_kerIdeal _⟩
          map_add' := fun a b ↦ Subtype.ext (by simp [inr_add])
          map_smul' := fun e h ↦ Subtype.ext (by
            change inr (Ideal.Quotient.mk (Ideal.span {s}) (e.fst * h)) =
              e * inr (Ideal.Quotient.mk (Ideal.span {s}) h)
            apply TrivSqZeroExt.ext
            · rw [fst_inr, fst_mul, fst_inr, mul_zero]
            · rw [snd_inr, snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero]
              change Ideal.Quotient.mk (Ideal.span {s}) (e.fst * h) =
                e.fst • Ideal.Quotient.mk (Ideal.span {s}) h
              rw [Algebra.smul_def, map_mul]
              rfl) }
    ∃ hfg : f ≫ g = 0, (ShortComplex.mk f g hfg).ShortExact := by
  intro E J _ f g
  have hfg : f ≫ g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    change inr (Ideal.Quotient.mk (Ideal.span {s}) (s * h)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨h, rfl⟩), inr_zero]
  refine ⟨hfg, ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_⟩
  · intro h
    simp only [Set.mem_range, f, g, ModuleCat.hom_ofHom]
    constructor
    · intro hh
      have h0 : Ideal.Quotient.mk (Ideal.span {s}) h = 0 :=
        inr_injective ((congrArg Subtype.val hh).trans (inr_zero H).symm)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact ⟨r, hr.symm⟩
    · rintro ⟨r, rfl⟩
      apply Subtype.ext
      change inr (Ideal.Quotient.mk (Ideal.span {s}) (s * r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩), inr_zero]
  · intro a b hab
    have hdiff : s * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 (a - b) hdiff)
  · intro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.snd
    refine ⟨r, Subtype.ext ?_⟩
    change inr (Ideal.Quotient.mk (Ideal.span {s}) r) = x
    apply TrivSqZeroExt.ext
    · rw [fst_inr, mem_kerIdeal_iff.mp hx]
    · rw [snd_inr, hr]

end IdealizationSetup

/-! ### Positive `Tor` vanishing and `s`-regularity on `M ⧸ J • ⊤` -/

section TorAndRegularity

variable {H : Type u} [CommRing H] {s : H}

/-- **Positive `Tor` vanishing for idealization**: for `s ∈ nonZeroDivisors H`,
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`, `J = kerIdeal H (H ⧸ Ideal.span {s})`, and an
`E`-module `M : ModuleCat.{u} E` of finite flat dimension, `Tor_i^E(H, M) = 0` and
`Tor_i^E(J, M) = 0` for every `i ≥ 1` (with `H` inflated along `fstHom`). -/
theorem isZero_Tor_quotient_and_kerIdeal (hs : s ∈ nonZeroDivisors H)
    (M : ModuleCat.{u} (TrivSqZeroExt H (H ⧸ Ideal.span {s})))
    (hM : Module.flatDimension (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module E H := Module.compHom H (fstHom H H (H ⧸ Ideal.span {s})).toRingHom
    ∀ i : ℕ, 1 ≤ i →
      IsZero (((Tor (ModuleCat.{u} E) i).obj (ModuleCat.of E H)).obj M) ∧
      IsZero (((Tor (ModuleCat.{u} E) i).obj (ModuleCat.of E J)).obj M) := by
  intro E J _
  let : Module E H := inflatedHModule H s
  obtain ⟨m, hm⟩ := Module.flatDimension_ne_top_iff.mp hM
  obtain ⟨_, hS2⟩ := shortExact_prod_to_kerIdeal hs
  suffices hDown : ∀ d : ℕ, ∀ i : ℕ, 1 ≤ i → m + 1 ≤ i + d →
      IsZero (((Tor (ModuleCat.{u} E) i).obj (ModuleCat.of E H)).obj M) ∧
      IsZero (((Tor (ModuleCat.{u} E) i).obj (ModuleCat.of E J)).obj M) from
    fun i hi ↦ hDown (m + 1) i hi (by omega)
  intro d
  induction d with
  | zero =>
    intro i _ hmi
    exact ⟨ModuleCat.isZero_Tor_of_hasFlatDimensionLE (ModuleCat.of E H) M hm i (by omega),
      ModuleCat.isZero_Tor_of_hasFlatDimensionLE (ModuleCat.of E J) M hm i (by omega)⟩
  | succ d ih =>
    intro i hi hmi
    have hJ_succ : IsZero (((Tor (ModuleCat.{u} E) (i + 1)).obj (ModuleCat.of E J)).obj M) :=
      (ih (i + 1) (by omega) (by omega)).2
    have hProd : IsZero (((Tor (ModuleCat.{u} E) i).obj (ModuleCat.of E (H × J))).obj M) :=
      ModuleCat.isZero_Tor_X₁_of_shortExact_of_flat_X₂ hS2 M hi hJ_succ
    exact ModuleCat.isZero_Tor_of_isZero_Tor_prod M hProd

variable (H s) in
/-- Universe-lifting ring equivalence between `TrivSqZeroExt H (H ⧸ Ideal.span {s})` and
`TrivSqZeroExt (ULift.{v} H) (ULift.{v} H ⧸ Ideal.span {ULift.up s})`. -/
private def uliftIdealizationRingEquiv :
    TrivSqZeroExt H (H ⧸ Ideal.span {s}) ≃+*
      TrivSqZeroExt (ULift.{v} H) (ULift.{v} H ⧸ Ideal.span {ULift.up s}) := by
  let Hw := ULift.{v} H
  let sw : Hw := ULift.up s
  let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
  let Ew := TrivSqZeroExt Hw (Hw ⧸ Ideal.span {sw})
  let eH : H ≃+* Hw :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eQ : (H ⧸ Ideal.span {s}) ≃+* (Hw ⧸ Ideal.span {sw}) :=
    Ideal.quotientEquiv (Ideal.span {s}) (Ideal.span {sw}) eH (by
      rw [Ideal.map_span, Set.image_singleton]; rfl)
  have hfst_mk_E : ∀ (a : H) (b : H ⧸ Ideal.span {s}), (inl a + inr b : E).fst = a :=
    fun a b ↦ by rw [fst_add, fst_inl, fst_inr, add_zero]
  have hsnd_mk_E : ∀ (a : H) (b : H ⧸ Ideal.span {s}), (inl a + inr b : E).snd = b :=
    fun a b ↦ by rw [snd_add, snd_inl, snd_inr, zero_add]
  have hfst_mk_Ew : ∀ (a : Hw) (b : Hw ⧸ Ideal.span {sw}), (inl a + inr b : Ew).fst = a :=
    fun a b ↦ by rw [fst_add, fst_inl, fst_inr, add_zero]
  have hsnd_mk_Ew : ∀ (a : Hw) (b : Hw ⧸ Ideal.span {sw}), (inl a + inr b : Ew).snd = b :=
    fun a b ↦ by rw [snd_add, snd_inl, snd_inr, zero_add]
  exact
    { toFun := fun x ↦ inl (eH x.fst) + inr (eQ x.snd)
      invFun := fun y ↦ inl (eH.symm y.fst) + inr (eQ.symm y.snd)
      left_inv := fun x ↦ by
        apply TrivSqZeroExt.ext
        · rw [hfst_mk_E, hfst_mk_Ew, eH.symm_apply_apply]
        · rw [hsnd_mk_E, hsnd_mk_Ew, eQ.symm_apply_apply]
      right_inv := fun y ↦ by
        apply TrivSqZeroExt.ext
        · rw [hfst_mk_Ew, hfst_mk_E, eH.apply_symm_apply]
        · rw [hsnd_mk_Ew, hsnd_mk_E, eQ.apply_symm_apply]
      map_add' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · rw [hfst_mk_Ew, fst_add, fst_add, hfst_mk_Ew, hfst_mk_Ew, map_add]
        · rw [hsnd_mk_Ew, snd_add, snd_add, hsnd_mk_Ew, hsnd_mk_Ew, map_add]
      map_mul' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · rw [hfst_mk_Ew, fst_mul, fst_mul, hfst_mk_Ew, hfst_mk_Ew, map_mul]
        · rw [hsnd_mk_Ew, snd_mul, snd_mul, hfst_mk_Ew, hsnd_mk_Ew, hfst_mk_Ew, hsnd_mk_Ew,
            op_smul_eq_smul, op_smul_eq_smul, map_add]
          congr 1
          · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y.snd
            rw [← hb]
            change eQ (Ideal.Quotient.mk _ (x.fst * b)) =
              Ideal.Quotient.mk _ (eH x.fst) * eQ (Ideal.Quotient.mk _ b)
            rw [map_mul, map_mul]; rfl
          · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.snd
            rw [← ha]
            change eQ (Ideal.Quotient.mk _ (y.fst * a)) =
              Ideal.Quotient.mk _ (eH y.fst) * eQ (Ideal.Quotient.mk _ a)
            rw [map_mul, map_mul]; rfl }

variable (H s) in
private theorem fst_uliftIdealizationRingEquiv
    (x : TrivSqZeroExt H (H ⧸ Ideal.span {s})) :
    (uliftIdealizationRingEquiv.{v} H s x).fst = ULift.up x.fst := by
  change (inl (ULift.up x.fst) + inr _ :
    TrivSqZeroExt (ULift.{v} H) (ULift.{v} H ⧸ Ideal.span {ULift.up s})).fst = ULift.up x.fst
  rw [fst_add, fst_inl, fst_inr, add_zero]

variable (H s) in
private theorem fst_uliftIdealizationRingEquiv_symm
    (y : TrivSqZeroExt (ULift.{v} H) (ULift.{v} H ⧸ Ideal.span {ULift.up s})) :
    ((uliftIdealizationRingEquiv.{v} H s).symm y).fst = ULift.down y.fst := by
  change (inl (ULift.down y.fst) + inr _ :
    TrivSqZeroExt H (H ⧸ Ideal.span {s})).fst = ULift.down y.fst
  rw [fst_add, fst_inl, fst_inr, add_zero]

variable (H s) in
private theorem uliftIdealizationRingEquiv_inl_self :
    uliftIdealizationRingEquiv.{v} H s (inl s) = inl (ULift.up s) := by
  let eH : H ≃+* ULift.{v} H :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eQ : (H ⧸ Ideal.span {s}) ≃+* (ULift.{v} H ⧸ Ideal.span {ULift.up s}) :=
    Ideal.quotientEquiv (Ideal.span {s}) (Ideal.span {ULift.up s}) eH (by
      rw [Ideal.map_span, Set.image_singleton]; rfl)
  apply TrivSqZeroExt.ext
  · rw [fst_uliftIdealizationRingEquiv, fst_inl, fst_inl]
  · change (inl (eH (inl s).fst) + inr (eQ (inl s).snd) :
      TrivSqZeroExt (ULift.{v} H) (ULift.{v} H ⧸ Ideal.span {ULift.up s})).snd =
      (inl (ULift.up s)).snd
    rw [snd_add, snd_inl, snd_inl, snd_inr, map_zero, add_zero, snd_inl]

/-- Same-universe regularity on `Mw ⧸ Jw • ⊤` from `Tor_1^Ew(Jw, Mw) = 0`. -/
private theorem isSMulRegular_inl_quotient_kerIdeal_same_univ (hs : s ∈ nonZeroDivisors H)
    (Mw : Type u) [AddCommGroup Mw] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) Mw]
    (hTor2 : IsZero (((Tor (ModuleCat.{u} (TrivSqZeroExt H (H ⧸ Ideal.span {s}))) 1).obj
      (ModuleCat.of (TrivSqZeroExt H (H ⧸ Ideal.span {s}))
        (kerIdeal H (H ⧸ Ideal.span {s})))).obj
      (ModuleCat.of (TrivSqZeroExt H (H ⧸ Ideal.span {s})) Mw))) :
    let Ew := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let Jw := kerIdeal H (H ⧸ Ideal.span {s})
    IsSMulRegular (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) (inl s : Ew) := by
  intro Ew Jw
  let : Module Ew H := inflatedHModule H s
  obtain ⟨_, hS3w⟩ := shortExact_mul_s_to_kerIdeal hs
  let eQuotw : (Ew ⧸ Jw) ≃+* H := quotientKerIdealRingEquiv H (H ⧸ Ideal.span {s})
  let eHwQ : (Ew ⧸ Jw) ≃ₗ[Ew] H :=
    { toFun := eQuotw
      invFun := eQuotw.symm
      left_inv := eQuotw.left_inv
      right_inv := eQuotw.right_inv
      map_add' := map_add eQuotw
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change eQuotw (Ideal.Quotient.mk Jw (r * a)) = r.fst * eQuotw (Ideal.Quotient.mk Jw a)
        rw [map_mul]
        rfl }
  let eNw : H ⊗[Ew] Mw ≃ₗ[Ew] (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) :=
    (eHwQ.symm.rTensor Mw).trans (TensorProduct.quotTensorEquivQuotSMul Mw Jw)
  let f3w : H →ₗ[Ew] H :=
    { toFun := fun h ↦ s * h
      map_add' := fun a b ↦ mul_add s a b
      map_smul' := fun e h ↦ by
        change s * (e.fst * h) = e.fst * (s * h); ring }
  have hf3w_inj : Function.Injective (f3w.rTensor Mw) :=
    ModuleCat.rTensor_injective_of_shortExact_of_isZero_Tor_one hS3w (ModuleCat.of Ew Mw) hTor2
  have heNw_smul : ∀ z : H ⊗[Ew] Mw, eNw (f3w.rTensor Mw z) = (inl s : Ew) • eNw z :=
    fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul h m =>
        have h1 : eHwQ.symm (s * h) = (inl s : Ew) • eHwQ.symm h := by
          apply eHwQ.injective
          rw [eHwQ.apply_symm_apply, map_smul, eHwQ.apply_symm_apply]
          rfl
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (eHwQ.symm h)
        change (TensorProduct.quotTensorEquivQuotSMul Mw Jw) (eHwQ.symm (s * h) ⊗ₜ[Ew] m) =
          (inl s : Ew) • (TensorProduct.quotTensorEquivQuotSMul Mw Jw) (eHwQ.symm h ⊗ₜ[Ew] m)
        rw [h1, ← hq]
        have hsm : (inl s : Ew) • Ideal.Quotient.mk Jw q = Ideal.Quotient.mk Jw (inl s * q) := rfl
        rw [hsm, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
          TensorProduct.quotTensorEquivQuotSMul_mk_tmul, mul_smul, Submodule.Quotient.mk_smul]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, smul_add, ha, hb]
  intro x y hxy
  obtain ⟨zx, rfl⟩ := eNw.surjective x
  obtain ⟨zy, rfl⟩ := eNw.surjective y
  have hxy' : (inl s : Ew) • eNw zx = (inl s : Ew) • eNw zy := hxy
  rw [← heNw_smul, ← heNw_smul] at hxy'
  rw [hf3w_inj (eNw.injective hxy')]

/-- Transferring regularity on `M ⧸ J • ⊤` across a compatible ring equivalence `eE : E ≃+* Ew`
and module equivalence `eM : M ≃+ Mw`. -/
private theorem isSMulRegular_quotient_of_ringEquiv {R : Type*} {s : R}
    {E : Type*} [CommRing E] {Ew : Type*} [CommRing Ew] (eE : E ≃+* Ew)
    {J : Ideal E} {Jw : Ideal Ew}
    (heJ : ∀ r : E, r ∈ J → eE r ∈ Jw) (heJ_symm : ∀ r : Ew, r ∈ Jw → eE.symm r ∈ J)
    {M : Type*} [AddCommGroup M] [Module E M] {Mw : Type*} [AddCommGroup Mw] [Module Ew Mw]
    (eM : M ≃+ Mw) (hMsmul : ∀ (r : E) (m : M), eM (r • m) = eE r • eM m)
    [SMul R (M ⧸ J • (⊤ : Submodule E M))]
    {r₀ : E} {rw₀ : Ew} (heEs : eE r₀ = rw₀)
    (hsm : ∀ m : M, s • (Submodule.Quotient.mk m : M ⧸ J • (⊤ : Submodule E M)) =
      Submodule.Quotient.mk (r₀ • m))
    (hinl_sw_reg : IsSMulRegular (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) rw₀) :
    IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s := by
  let toNw : (M ⧸ J • (⊤ : Submodule E M)) →+ (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) :=
    QuotientAddGroup.lift (J • (⊤ : Submodule E M)).toAddSubgroup
      ((Jw • (⊤ : Submodule Ew Mw)).mkQ.toAddMonoidHom.comp eM.toAddMonoidHom)
      (fun m hm ↦ by
        refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        refine Submodule.smul_induction_on hm (fun r hr x _ ↦ ?_)
          (fun u v hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        change eM (r • x) ∈ Jw • (⊤ : Submodule Ew Mw)
        rw [hMsmul]
        exact Submodule.smul_mem_smul (heJ r hr) Submodule.mem_top)
  let fromNw : (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) →+ (M ⧸ J • (⊤ : Submodule E M)) :=
    QuotientAddGroup.lift (Jw • (⊤ : Submodule Ew Mw)).toAddSubgroup
      ((J • (⊤ : Submodule E M)).mkQ.toAddMonoidHom.comp eM.symm.toAddMonoidHom)
      (fun m hm ↦ by
        refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
        refine Submodule.smul_induction_on hm (fun r hr x _ ↦ ?_)
          (fun u v hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
        have hMsymm : eM.symm (r • x) = eE.symm r • eM.symm x := by
          apply eM.injective
          rw [eM.apply_symm_apply, hMsmul, eE.apply_symm_apply, eM.apply_symm_apply]
        change eM.symm (r • x) ∈ J • (⊤ : Submodule E M)
        rw [hMsymm]
        exact Submodule.smul_mem_smul (heJ_symm r hr) Submodule.mem_top)
  let eN : (M ⧸ J • (⊤ : Submodule E M)) ≃+ (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) :=
    { toFun := toNw
      invFun := fromNw
      left_inv := fun x ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
        change Submodule.Quotient.mk (eM.symm (eM m)) = Submodule.Quotient.mk m
        rw [eM.symm_apply_apply]
      right_inv := fun y ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
        change Submodule.Quotient.mk (eM (eM.symm m)) = Submodule.Quotient.mk m
        rw [eM.apply_symm_apply]
      map_add' := map_add toNw }
  have heN_s : ∀ z : M ⧸ J • (⊤ : Submodule E M),
      eN (s • z) = rw₀ • eN z := fun z ↦ by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [Submodule.mkQ_apply, hsm m]
    change Submodule.Quotient.mk (eM (r₀ • m)) = rw₀ • Submodule.Quotient.mk (eM m)
    rw [hMsmul, heEs, Submodule.Quotient.mk_smul]
  intro x y hxy
  have hxy' : s • x = s • y := hxy
  apply eN.injective
  apply hinl_sw_reg
  change rw₀ • eN x = rw₀ • eN y
  rw [← heN_s x, ← heN_s y, hxy']

/-- Transferring injectivity of `J.subtype.rTensor M` across a compatible ring equivalence
`eE : E ≃+* Ew`, ideal equivalence `eJ : J ≃+ Jw`, and module equivalence `eM : M ≃+ Mw`. -/
private theorem subtype_rTensor_injective_of_ringEquiv {E : Type*} [CommRing E]
    {Ew : Type*} [CommRing Ew] (eE : E ≃+* Ew) {J : Ideal E} {Jw : Ideal Ew}
    (eJ : J ≃+ Jw) (heJ_val : ∀ x : J, (eJ x : Ew) = eE x.1)
    {M : Type*} [AddCommGroup M] [Module E M] {Mw : Type*} [AddCommGroup Mw] [Module Ew Mw]
    (eM : M ≃+ Mw) (hMsmul : ∀ (r : E) (m : M), eM (r • m) = eE r • eM m)
    (hJw_inj : Function.Injective (Jw.subtype.rTensor Mw)) :
    Function.Injective (J.subtype.rTensor M) := by
  have hJsmul : ∀ (r : E) (x : J), eJ (r • x) = eE r • eJ x := fun r x ↦
    Subtype.ext (by
      change (eJ (r • x) : Ew) = eE r * (eJ x : Ew)
      rw [heJ_val, heJ_val]
      exact map_mul eE r x.1)
  let toJwMw_bilin : J →+ M →+ (Jw ⊗[Ew] Mw) :=
    AddMonoidHom.mk'
      (fun x ↦ AddMonoidHom.mk' (fun m ↦ eJ x ⊗ₜ[Ew] eM m)
        (fun m₁ m₂ ↦ by rw [map_add, tmul_add]))
      (fun x₁ x₂ ↦ AddMonoidHom.ext fun m ↦ by
        change eJ (x₁ + x₂) ⊗ₜ[Ew] eM m = eJ x₁ ⊗ₜ[Ew] eM m + eJ x₂ ⊗ₜ[Ew] eM m
        rw [map_add, add_tmul])
  let toJwMw : (J ⊗[E] M) →+ (Jw ⊗[Ew] Mw) :=
    TensorProduct.liftAddHom toJwMw_bilin fun r x m ↦ by
      change eJ (r • x) ⊗ₜ[Ew] eM m = eJ x ⊗ₜ[Ew] eM (r • m)
      rw [hJsmul, hMsmul, TensorProduct.smul_tmul]
  let fromJwMw_bilin : Jw →+ Mw →+ (J ⊗[E] M) :=
    AddMonoidHom.mk'
      (fun y ↦ AddMonoidHom.mk' (fun m ↦ eJ.symm y ⊗ₜ[E] eM.symm m)
        (fun m₁ m₂ ↦ by rw [map_add, tmul_add]))
      (fun y₁ y₂ ↦ AddMonoidHom.ext fun m ↦ by
        change eJ.symm (y₁ + y₂) ⊗ₜ[E] eM.symm m =
          eJ.symm y₁ ⊗ₜ[E] eM.symm m + eJ.symm y₂ ⊗ₜ[E] eM.symm m
        rw [map_add, add_tmul])
  let fromJwMw : (Jw ⊗[Ew] Mw) →+ (J ⊗[E] M) :=
    TensorProduct.liftAddHom fromJwMw_bilin fun r y m ↦ by
      have hJsymm : eJ.symm (r • y) = eE.symm r • eJ.symm y := by
        apply eJ.injective
        rw [eJ.apply_symm_apply, hJsmul, eE.apply_symm_apply, eJ.apply_symm_apply]
      have hMsymm : eM.symm (r • m) = eE.symm r • eM.symm m := by
        apply eM.injective
        rw [eM.apply_symm_apply, hMsmul, eE.apply_symm_apply, eM.apply_symm_apply]
      change eJ.symm (r • y) ⊗ₜ[E] eM.symm m = eJ.symm y ⊗ₜ[E] eM.symm (r • m)
      rw [hJsymm, hMsymm, TensorProduct.smul_tmul]
  have hleft : ∀ t : J ⊗[E] M, fromJwMw (toJwMw t) = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x m =>
      change eJ.symm (eJ x) ⊗ₜ[E] eM.symm (eM m) = x ⊗ₜ[E] m
      rw [eJ.symm_apply_apply, eM.symm_apply_apply]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  let toEwMw_bilin : E →+ M →+ (Ew ⊗[Ew] Mw) :=
    AddMonoidHom.mk'
      (fun x ↦ AddMonoidHom.mk' (fun m ↦ eE x ⊗ₜ[Ew] eM m)
        (fun m₁ m₂ ↦ by rw [map_add, tmul_add]))
      (fun x₁ x₂ ↦ AddMonoidHom.ext fun m ↦ by
        change eE (x₁ + x₂) ⊗ₜ[Ew] eM m = eE x₁ ⊗ₜ[Ew] eM m + eE x₂ ⊗ₜ[Ew] eM m
        rw [map_add, add_tmul])
  let toEwMw : (E ⊗[E] M) →+ (Ew ⊗[Ew] Mw) :=
    TensorProduct.liftAddHom toEwMw_bilin fun r x m ↦ by
      change eE (r * x) ⊗ₜ[Ew] eM m = eE x ⊗ₜ[Ew] eM (r • m)
      rw [map_mul, ← smul_eq_mul, hMsmul, TensorProduct.smul_tmul]
  have hsq : ∀ t : J ⊗[E] M,
      toEwMw (J.subtype.rTensor M t) = Jw.subtype.rTensor Mw (toJwMw t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x m =>
      change eE x.1 ⊗ₜ[Ew] eM m = (eJ x : Ew) ⊗ₜ[Ew] eM m
      rw [heJ_val]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  intro t₁ t₂ ht
  have h2 : toJwMw t₁ = toJwMw t₂ := hJw_inj (by rw [← hsq, ← hsq, ht])
  rw [← hleft t₁, ← hleft t₂, h2]

/-- Universe-polymorphic injectivity and regularity for idealizations: for any `E`-module
`M : Type v` (with `[Small.{v} H]`) of finite flat dimension,
1. `J.subtype.rTensor M` is injective, and
2. `s` is regular on `N = M ⧸ J • ⊤` (viewed as an `H`-module via `inl : H →+* E`). -/
theorem kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H)
    {M : Type v} [AddCommGroup M] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : Module.flatDimension (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [Algebra.smul_def, mul_smul]⟩
    Function.Injective (J.subtype.rTensor M) ∧
      IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s := by
  intro E J _ _
  have : Small.{v} E := by
    have : Small.{v} (H ⧸ Ideal.span {s}) := small_of_surjective Ideal.Quotient.mk_surjective
    exact small_of_injective (f := fun x : E ↦ (x.fst, x.snd)) fun a b h ↦
      TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let Hw := ULift.{v} H
  let sw : Hw := ULift.up s
  have hsw : sw ∈ nonZeroDivisors Hw := by
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun a ha ↦ ULift.down_injective
        ((mem_nonZeroDivisors_iff.mp hs).1 a.down (congrArg ULift.down ha)),
      fun a ha ↦ ULift.down_injective
        ((mem_nonZeroDivisors_iff.mp hs).2 a.down (congrArg ULift.down ha))⟩
  let Ew := TrivSqZeroExt Hw (Hw ⧸ Ideal.span {sw})
  let Jw := kerIdeal Hw (Hw ⧸ Ideal.span {sw})
  let eE : E ≃+* Ew := uliftIdealizationRingEquiv.{v} H s
  have heE_fst : ∀ x : E, (eE x).fst = ULift.up x.fst :=
    fst_uliftIdealizationRingEquiv.{v} H s
  have heE_symm_fst : ∀ y : Ew, (eE.symm y).fst = ULift.down y.fst :=
    fst_uliftIdealizationRingEquiv_symm.{v} H s
  let Mw := ULift.{u} M
  let : Module Ew Mw := Module.compHom Mw eE.symm.toRingHom
  let eMadd : M ≃+ Mw :=
    { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  have hMsmul : ∀ (r : E) (m : M), eMadd (r • m) = eE r • eMadd m := fun r m ↦ by
    change ULift.up (r • m) = ULift.up ((eE.symm (eE r)) • m)
    rw [eE.symm_apply_apply]
  have hMw_fd : Module.flatDimension Ew Mw ≠ ⊤ := by
    rwa [← Module.flatDimension_eq_of_ringEquiv eE eMadd hMsmul]
  have hTor := isZero_Tor_quotient_and_kerIdeal hsw (ModuleCat.of Ew Mw) hMw_fd 1 le_rfl
  let : Module Ew Hw := inflatedHModule Hw sw
  obtain ⟨_, hS1w⟩ := shortExact_kerIdeal_to_quotient Hw sw
  have hJw_inj : Function.Injective (Jw.subtype.rTensor Mw) :=
    ModuleCat.rTensor_injective_of_shortExact_of_isZero_Tor_one hS1w (ModuleCat.of Ew Mw) hTor.1
  let eJ : J ≃+ Jw :=
    { toFun := fun x ↦ ⟨eE x.1, by
        rw [mem_kerIdeal_iff, heE_fst, mem_kerIdeal_iff.mp x.2]
        rfl⟩
      invFun := fun y ↦ ⟨eE.symm y.1, by
        rw [mem_kerIdeal_iff, heE_symm_fst, mem_kerIdeal_iff.mp y.2]
        rfl⟩
      left_inv := fun x ↦ Subtype.ext (eE.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eE.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add eE x.1 y.1) }
  have h1 : Function.Injective (J.subtype.rTensor M) :=
    subtype_rTensor_injective_of_ringEquiv eE eJ (fun _ ↦ rfl) eMadd hMsmul hJw_inj
  have hinl_sw_reg : IsSMulRegular (Mw ⧸ Jw • (⊤ : Submodule Ew Mw)) (inl sw : Ew) :=
    isSMulRegular_inl_quotient_kerIdeal_same_univ hsw Mw hTor.2
  have h2 : IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s :=
    isSMulRegular_quotient_of_ringEquiv eE
      (fun r hr ↦ by rw [mem_kerIdeal_iff, heE_fst, mem_kerIdeal_iff.mp hr]; rfl)
      (fun r hr ↦ by rw [mem_kerIdeal_iff, heE_symm_fst, mem_kerIdeal_iff.mp hr]; rfl)
      eMadd hMsmul (uliftIdealizationRingEquiv_inl_self.{v} H s) (fun _ ↦ rfl) hinl_sw_reg
  exact ⟨h1, h2⟩

/-- **Regularity on the reduction modulo `J`**: if `M` has finite flat dimension over
`E = TrivSqZeroExt H (H ⧸ Ideal.span {s})`, then `s` is regular on
`M ⧸ kerIdeal H (H ⧸ Ideal.span {s}) • ⊤` (viewed as an `H`-module via `inl : H →+* E`). -/
theorem isSMulRegular_quotient_kerIdeal_of_flatDimension_ne_top [Small.{v} H]
    (hs : s ∈ nonZeroDivisors H)
    {M : Type v} [AddCommGroup M] [Module (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M]
    (hM : Module.flatDimension (TrivSqZeroExt H (H ⧸ Ideal.span {s})) M ≠ ⊤) :
    let E := TrivSqZeroExt H (H ⧸ Ideal.span {s})
    let J := kerIdeal H (H ⧸ Ideal.span {s})
    let _ : Module H M := Module.compHom M (algebraMap H E)
    have : IsScalarTower H E M :=
      ⟨fun r e m ↦ by
        change (r • e) • m = (algebraMap H E r) • (e • m)
        rw [Algebra.smul_def, mul_smul]⟩
    IsSMulRegular (M ⧸ J • (⊤ : Submodule E M)) s :=
  (kerIdeal_rTensor_injective_and_isSMulRegular_of_flatDimension_ne_top hs hM).2

end TorAndRegularity

end TrivSqZeroExt
