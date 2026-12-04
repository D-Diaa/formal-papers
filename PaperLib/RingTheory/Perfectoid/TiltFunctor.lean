/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Huber.Prod
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Gauge
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Plus

import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# Topological Equivalences, Product Decompositions, and Spectral Gauges on Analytic Tilts

Building on `TauCeti.RingTheory.Perfectoid.Basic`,
`TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv`, `TauCeti.RingTheory.Perfectoid.UniformTilt.Plus`,
`TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Gauge`, and
`PaperLib.RingTheory.Huber.Prod`, this module develops topological and product properties of
analytic tilts and compatible pseudouniformizer root systems under standard Lean axioms:

1. **Product topological nilpotence of `p`**: `(p : B × C)` is topologically nilpotent whenever
   `(p : B)` and `(p : C)` are (`PaperLib.Perfectoid.isTopologicallyNilpotent_natCast_prod`).
2. **Homeomorphisms and integral-tilt equivalences**: upgrading `RingEquiv.uniformTilt` from
   `TauCeti.RingTheory.Perfectoid.UniformTilt.Equiv` to a homeomorphism
   `PaperLib.Perfectoid.uniformTilt.congrHomeomorph` and restricting it to integral tilts
   `PaperLib.Perfectoid.uniformTilt.plusSubringCongrEquiv` whenever `e` carries `B⁺` onto `C⁺`.
3. **Binary product decompositions of `uniformTilt` and `plusSubring`**: for complete Hausdorff
   uniform Tate rings `B` and `C` in which `p` is topologically nilpotent, the canonical
   projections identify `uniformTilt p (B × C)` with `uniformTilt p B × uniformTilt p C` as a ring
   (`PaperLib.Perfectoid.uniformTilt.prodRingEquiv`) and as a topological space
   (`PaperLib.Perfectoid.uniformTilt.prodHomeomorph`), restricting to
   `PaperLib.Perfectoid.uniformTilt.plusSubringProdEquiv` on product rings of integral elements.
4. **Transport, product construction, and spectral gauge invariance on `PseudoUniformizerRoots`**:
   compatible `p`-power root systems of pseudouniformizers transport bijectively along topological
   ring isomorphisms (`PaperLib.Perfectoid.PseudoUniformizerRoots.mapEquiv`), preserve spectral
   gauges on uniform Huber rings (`PaperLib.Perfectoid.PseudoUniformizerRoots.gauge_mapEquiv`), and
   pair coordinatewise on binary products (`PaperLib.Perfectoid.PseudoUniformizerRoots.prod`),
   witnessed nontrivially on `ℂ_[p]` and `ℂ_[p] × ℂ_[p]`.

## Main definitions

* `PaperLib.Perfectoid.uniformTilt.congrHomeomorph`: homeomorphism on analytic tilts induced by a
  topological ring isomorphism.
* `PaperLib.Perfectoid.uniformTilt.plusSubringCongrEquiv`: induced ring isomorphism on integral
  tilts.
* `PaperLib.Perfectoid.uniformTilt.prodSymmRingHom`,
  `PaperLib.Perfectoid.uniformTilt.prodRingEquiv`,
  `PaperLib.Perfectoid.uniformTilt.prodHomeomorph`,
  `PaperLib.Perfectoid.uniformTilt.plusSubringProdEquiv`: binary product ring isomorphism and
  homeomorphism for analytic tilts and integral tilts.
* `PaperLib.Perfectoid.PseudoUniformizerRoots.mapOfRingEquiv`,
  `PaperLib.Perfectoid.PseudoUniformizerRoots.mapEquiv`,
  `PaperLib.Perfectoid.PseudoUniformizerRoots.prod`: transport bijection and binary product
  construction for compatible pseudouniformizer root systems.

## Main results

* `PaperLib.Perfectoid.isTopologicallyNilpotent_natCast_prod`: factorwise topological nilpotence
  of `(p : B × C)` in binary product rings.
* `PaperLib.Perfectoid.uniformTilt.congrHomeomorph_refl`,
  `PaperLib.Perfectoid.uniformTilt.congrHomeomorph_trans`,
  `PaperLib.Perfectoid.uniformTilt.congrHomeomorph_symm`: functoriality of `congrHomeomorph`.
* `PaperLib.Perfectoid.uniformTilt.continuous_prodRingEquiv`,
  `PaperLib.Perfectoid.uniformTilt.continuous_prodRingEquiv_symm`: continuity of the product tilt
  equivalence and its inverse.
* `PaperLib.Perfectoid.PseudoUniformizerRoots.gauge_mapEquiv`: invariance of the spectral gauge
  under topological ring isomorphisms of uniform Huber rings.
* `PaperLib.Perfectoid.nontrivial_uniformTilt_prod_and_gauge_padicComplex`: `[Nontrivial]`
  non-vacuity witness on `ℂ_[p]` and `ℂ_[p] × ℂ_[p]`.

## References

* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020), Annals of
  Mathematics Studies 207, Ch. 6, Theorem 6.2.7, ISBN 978-0-691-20209-9, MR4446467.
-/

public section

namespace PaperLib.Perfectoid

open TauCeti.Huber TauCeti.Perfectoid

/-! ### Topological nilpotence of `p` in binary products -/

section ProdNilpotent

variable (p : ℕ) {B C : Type*} [Semiring B] [TopologicalSpace B] [Semiring C]
  [TopologicalSpace C]

/-- If `(p : B)` and `(p : C)` are topologically nilpotent in `B` and `C`, then `(p : B × C)` is
topologically nilpotent in the product `B × C`. -/
theorem isTopologicallyNilpotent_natCast_prod
    (hB : IsTopologicallyNilpotent (p : B)) (hC : IsTopologicallyNilpotent (p : C)) :
    IsTopologicallyNilpotent (p : B × C) :=
  Prod.isTopologicallyNilpotent_iff.mpr ⟨hB, hC⟩

end ProdNilpotent

/-! ### Topological ring equivalences and binary product decompositions of `uniformTilt` -/

namespace uniformTilt

open TauCeti.Perfectoid.uniformTilt

section Congr

variable {p : ℕ} [Fact p.Prime] {B C D : Type*}
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))]
  [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [IsUniform D]
  [Fact (IsTopologicallyNilpotent (p : D))]

/-- Homeomorphism between analytic tilts induced by a topological ring isomorphism `e : B ≃+* C`,
upgrading `RingEquiv.uniformTilt`. -/
@[expose]
noncomputable def congrHomeomorph (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm) :
    uniformTilt p B ≃ₜ uniformTilt p C where
  toEquiv := (e.uniformTilt (p := p) he he_symm).toEquiv
  continuous_toFun := e.continuous_uniformTilt he he_symm
  continuous_invFun := by
    change Continuous ⇑(e.uniformTilt (p := p) he he_symm).symm
    rw [← RingEquiv.uniformTilt_symm (p := p) e he he_symm]
    exact e.symm.continuous_uniformTilt he_symm he

/-- Unfolding equation for `PaperLib.Perfectoid.uniformTilt.congrHomeomorph`. -/
theorem congrHomeomorph_def (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm) :
    congrHomeomorph (p := p) e he he_symm = ⟨(e.uniformTilt (p := p) he he_symm).toEquiv,
      e.continuous_uniformTilt he he_symm,
      by change Continuous ⇑(e.uniformTilt (p := p) he he_symm).symm
         rw [← RingEquiv.uniformTilt_symm (p := p) e he he_symm]
         exact e.symm.continuous_uniformTilt he_symm he⟩ :=
  rfl

/-- The underlying function of `congrHomeomorph e` agrees with `e.uniformTilt`. -/
@[simp]
theorem coe_congrHomeomorph (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm) :
    ⇑(congrHomeomorph (p := p) e he he_symm) = ⇑(e.uniformTilt (p := p) he he_symm) :=
  rfl

/-- Evaluating `congrHomeomorph e` at `x` agrees with `e.uniformTilt x`. -/
@[grind =]
theorem congrHomeomorph_apply (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm)
    (x : uniformTilt p B) :
    congrHomeomorph (p := p) e he he_symm x = e.uniformTilt (p := p) he he_symm x :=
  rfl

/-- Tilting homeomorphisms commutes with taking the inverse of a topological ring isomorphism. -/
@[simp, grind =]
theorem congrHomeomorph_symm (e : B ≃+* C) (he_symm : Continuous e.symm)
    (he_ss : Continuous e.symm.symm) :
    congrHomeomorph (p := p) e.symm he_symm he_ss =
      (congrHomeomorph (p := p) e
        (by rw [← RingEquiv.symm_symm e]; exact he_ss) he_symm).symm :=
  Homeomorph.ext fun x ↦
    congrArg (fun (f : uniformTilt p C ≃+* uniformTilt p B) ↦ f x)
      (RingEquiv.uniformTilt_symm (p := p) e
        (by rw [← RingEquiv.symm_symm e]; exact he_ss) he_symm)

/-- The underlying function of `(congrHomeomorph e).symm` agrees with `(e.uniformTilt).symm`. -/
@[simp]
theorem coe_congrHomeomorph_symm (e : B ≃+* C) (he : Continuous e)
    (he_symm : Continuous e.symm) :
    ⇑(congrHomeomorph (p := p) e he he_symm).symm = ⇑(e.uniformTilt (p := p) he he_symm).symm :=
  rfl

/-- Evaluating `(congrHomeomorph e).symm` at `y` agrees with `(e.uniformTilt).symm y`. -/
@[grind =]
theorem congrHomeomorph_symm_apply (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm)
    (y : uniformTilt p C) :
    (congrHomeomorph (p := p) e he he_symm).symm y =
      (e.uniformTilt (p := p) he he_symm).symm y :=
  rfl

/-- Applying `congrHomeomorph` to `RingEquiv.refl B` yields the identity homeomorphism on
`uniformTilt p B`. -/
@[simp, grind =]
theorem congrHomeomorph_refl
    (he : Continuous (RingEquiv.refl B) := by rw [RingEquiv.coe_refl]; exact continuous_id)
    (he_symm : Continuous (RingEquiv.refl B).symm := by
      rw [RingEquiv.symm_refl, RingEquiv.coe_refl]; exact continuous_id) :
    congrHomeomorph (p := p) (RingEquiv.refl B) he he_symm =
      Homeomorph.refl (uniformTilt p B) :=
  Homeomorph.ext fun x ↦
    congrArg (fun (f : uniformTilt p B ≃+* uniformTilt p B) ↦ f x)
      (RingEquiv.uniformTilt_refl (p := p) (B := B))

/-- Composition of `congrHomeomorph` matches composition of topological ring isomorphisms. -/
@[simp, grind =]
theorem congrHomeomorph_trans (e₁ : B ≃+* C) (he₁ : Continuous e₁) (he₁_symm : Continuous e₁.symm)
    (e₂ : C ≃+* D) (he₂ : Continuous e₂) (he₂_symm : Continuous e₂.symm) :
    (congrHomeomorph (p := p) e₁ he₁ he₁_symm).trans (congrHomeomorph e₂ he₂ he₂_symm) =
      congrHomeomorph (e₁.trans e₂)
        (by rw [RingEquiv.coe_trans]; exact he₂.comp he₁)
        (by rw [RingEquiv.symm_trans, RingEquiv.coe_trans]; exact he₁_symm.comp he₂_symm) :=
  Homeomorph.ext fun x ↦
    congrArg (fun (f : uniformTilt p B ≃+* uniformTilt p D) ↦ f x)
      (RingEquiv.uniformTilt_trans (p := p) e₁ he₁ he₁_symm e₂ he₂ he₂_symm).symm

/-- Restriction of `RingEquiv.uniformTilt` to integral tilts
`plusSubring p hB ≃+* plusSubring p hC` whenever `e` carries `Bplus` onto `Cplus`. -/
@[expose]
noncomputable def plusSubringCongrEquiv {Bplus : Subring B} {Cplus : Subring C}
    (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm)
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : Bplus.map e.toRingHom = Cplus) :
    plusSubring p hB ≃+* plusSubring p hC :=
  (e.uniformTilt (p := p) he he_symm).restrict (plusSubring p hB) (plusSubring p hC) fun x ↦ by
    rw [mem_plusSubring_iff_coeff_zero, mem_plusSubring_iff_coeff_zero,
      RingEquiv.coeff_uniformTilt, ← hBC, RingEquiv.toRingHom_eq_coe, Subring.mem_map_equiv]
    simp only [RingEquiv.symm_apply_apply]

/-- Coercing `plusSubringCongrEquiv` to `uniformTilt p C` agrees with `e.uniformTilt`. -/
@[simp, grind =]
theorem coe_plusSubringCongrEquiv {Bplus : Subring B} {Cplus : Subring C}
    (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm)
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : Bplus.map e.toRingHom = Cplus) (x : plusSubring p hB) :
    (plusSubringCongrEquiv e he he_symm hB hC hBC x : uniformTilt p C) =
      e.uniformTilt he he_symm x :=
  rfl

/-- Coercing `(plusSubringCongrEquiv ...).symm` to `uniformTilt p B` agrees with
`(e.uniformTilt ...).symm`. -/
@[simp, grind =]
theorem coe_plusSubringCongrEquiv_symm {Bplus : Subring B} {Cplus : Subring C}
    (e : B ≃+* C) (he : Continuous e) (he_symm : Continuous e.symm)
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : Bplus.map e.toRingHom = Cplus) (y : plusSubring p hC) :
    ((plusSubringCongrEquiv e he he_symm hB hC hBC).symm y : uniformTilt p B) =
      (e.uniformTilt he he_symm).symm y :=
  rfl

end Congr

section Prod

variable {p : ℕ} [Fact p.Prime] {B C : Type*}
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))]

/-- Section-local `Fact` witness that `(p : B × C)` is topologically nilpotent. -/
local instance instFactIsTopologicallyNilpotentProd :
    Fact (IsTopologicallyNilpotent (p : B × C)) :=
  ⟨isTopologicallyNilpotent_natCast_prod p Fact.out Fact.out⟩

/-- Coordinatewise pairing homomorphism
`uniformTilt p B × uniformTilt p C →+* uniformTilt p (B × C)` inverse to the canonical projection
homomorphism. -/
@[expose]
noncomputable def prodSymmRingHom :
    uniformTilt p B × uniformTilt p C →+* uniformTilt p (B × C) where
  toFun xy := mk (fun n ↦ (coeff p B n xy.1, coeff p C n xy.2))
    (fun n ↦ Prod.ext (coeff_pow_p xy.1 n) (coeff_pow_p xy.2 n))
  map_one' := ext fun n ↦ by
    simp only [coeff_mk, Prod.fst_one, map_one, Prod.snd_one, Prod.mk_one_one]
  map_mul' x y := ext fun n ↦ by
    simp only [coeff_mk, Prod.fst_mul, map_mul, Prod.snd_mul, Prod.mk_mul_mk]
  map_zero' := ext fun n ↦ by
    simp only [coeff_mk, Prod.fst_zero, coeff_zero, Prod.snd_zero, Prod.mk_zero_zero]
  map_add' x y := ext fun n ↦ by
    rw [coeff_mk]
    refine tendsto_nhds_unique ?_ (coeff_add _ _ n)
    simpa only [coeff_mk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.pow_mk] using
      (coeff_add x.1 y.1 n).prodMk_nhds (coeff_add x.2 y.2 n)

/-- Evaluating the `n`-th coordinate of `prodSymmRingHom xy` pairs the `n`-th coordinates of `xy.1`
and `xy.2`. -/
@[simp, grind =]
theorem coeff_prodSymmRingHom (xy : uniformTilt p B × uniformTilt p C) (n : ℕ) :
    coeff p (B × C) n (prodSymmRingHom xy) = (coeff p B n xy.1, coeff p C n xy.2) :=
  coeff_mk _ _ n

/-- Canonical ring isomorphism between the analytic tilt of a binary product `B × C` of complete
Hausdorff uniform Tate rings and the product `uniformTilt p B × uniformTilt p C` of their tilts. -/
@[expose]
noncomputable def prodRingEquiv :
    uniformTilt p (B × C) ≃+* uniformTilt p B × uniformTilt p C :=
  let toHom : uniformTilt p (B × C) →+* uniformTilt p B × uniformTilt p C :=
    (map (p := p) (RingHom.fst B C) continuous_fst).prod
      (map (p := p) (RingHom.snd B C) continuous_snd)
  RingEquiv.ofRingHom toHom prodSymmRingHom
    (RingHom.ext fun xy ↦ Prod.ext
      (ext fun n ↦ by
        simp only [toHom, RingHom.coe_comp, RingHom.prod_apply, Function.comp_apply,
          RingHom.id_apply]
        exact (coeff_map (RingHom.fst B C) continuous_fst (prodSymmRingHom xy) n).trans
          (by simp only [RingHom.coe_fst, coeff_prodSymmRingHom]))
      (ext fun n ↦ by
        simp only [toHom, RingHom.coe_comp, RingHom.prod_apply, Function.comp_apply,
          RingHom.id_apply]
        exact (coeff_map (RingHom.snd B C) continuous_snd (prodSymmRingHom xy) n).trans
          (by simp only [RingHom.coe_snd, coeff_prodSymmRingHom])))
    (RingHom.ext fun z ↦ ext fun n ↦ by
      simp only [toHom, RingHom.coe_comp, RingHom.prod_apply, Function.comp_apply,
        RingHom.id_apply, coeff_prodSymmRingHom]
      exact Prod.ext
        (coeff_map (RingHom.fst B C) continuous_fst z n)
        (coeff_map (RingHom.snd B C) continuous_snd z n))

/-- Underlying ring homomorphism of `PaperLib.Perfectoid.uniformTilt.prodRingEquiv`. -/
theorem prodRingEquiv_def :
    (prodRingEquiv (p := p) (B := B) (C := C)).toRingHom =
      (map (p := p) (RingHom.fst B C) (by rw [RingHom.coe_fst]; exact continuous_fst)).prod
        (map (p := p) (RingHom.snd B C) (by rw [RingHom.coe_snd]; exact continuous_snd)) :=
  rfl

/-- The first component of `prodRingEquiv z` is the tilt map induced by `RingHom.fst B C`. -/
@[simp, grind =]
theorem fst_prodRingEquiv (z : uniformTilt p (B × C)) :
    (prodRingEquiv (p := p) z).1 =
      map (p := p) (RingHom.fst B C) (by rw [RingHom.coe_fst]; exact continuous_fst) z :=
  rfl

/-- The second component of `prodRingEquiv z` is the tilt map induced by `RingHom.snd B C`. -/
@[simp, grind =]
theorem snd_prodRingEquiv (z : uniformTilt p (B × C)) :
    (prodRingEquiv (p := p) z).2 =
      map (p := p) (RingHom.snd B C) (by rw [RingHom.coe_snd]; exact continuous_snd) z :=
  rfl

/-- Evaluating the `n`-th coordinate of `prodRingEquiv.symm xy` pairs the `n`-th coordinates of
`xy.1` and `xy.2`. -/
@[simp, grind =]
theorem coeff_prodRingEquiv_symm (xy : uniformTilt p B × uniformTilt p C) (n : ℕ) :
    coeff p (B × C) n ((prodRingEquiv (p := p)).symm xy) =
      (coeff p B n xy.1, coeff p C n xy.2) :=
  coeff_prodSymmRingHom xy n

/-- Continuity of the binary product tilt isomorphism `prodRingEquiv`. -/
@[fun_prop, continuity]
theorem continuous_prodRingEquiv :
    Continuous (prodRingEquiv (p := p) (B := B) (C := C)) :=
  (continuous_map (RingHom.fst B C) continuous_fst).prodMk
    (continuous_map (RingHom.snd B C) continuous_snd)

/-- Continuity of the inverse binary product tilt isomorphism `prodRingEquiv.symm`. -/
@[fun_prop, continuity]
theorem continuous_prodRingEquiv_symm :
    Continuous (prodRingEquiv (p := p) (B := B) (C := C)).symm :=
  continuous_iff.mpr fun n ↦ by
    simp only [coeff_prodRingEquiv_symm]
    exact ((continuous_coeff n).comp continuous_fst).prodMk
      ((continuous_coeff n).comp continuous_snd)

/-- Canonical homeomorphism between `uniformTilt p (B × C)` and
`uniformTilt p B × uniformTilt p C`. -/
@[expose]
noncomputable def prodHomeomorph :
    uniformTilt p (B × C) ≃ₜ uniformTilt p B × uniformTilt p C where
  toEquiv := (prodRingEquiv (p := p)).toEquiv
  continuous_toFun := continuous_prodRingEquiv
  continuous_invFun := continuous_prodRingEquiv_symm

/-- Unfolding equation for `PaperLib.Perfectoid.uniformTilt.prodHomeomorph`. -/
theorem prodHomeomorph_def : prodHomeomorph (p := p) (B := B) (C := C) =
    ⟨(prodRingEquiv (p := p)).toEquiv, continuous_prodRingEquiv, continuous_prodRingEquiv_symm⟩ :=
  rfl

/-- The underlying function of `prodHomeomorph` agrees with `prodRingEquiv`. -/
@[simp]
theorem coe_prodHomeomorph :
    ⇑(prodHomeomorph (p := p) (B := B) (C := C)) = ⇑(prodRingEquiv (p := p) (B := B) (C := C)) :=
  rfl

/-- Evaluating `prodHomeomorph` at `z` agrees with `prodRingEquiv z`. -/
@[grind =]
theorem prodHomeomorph_apply (z : uniformTilt p (B × C)) :
    prodHomeomorph (p := p) (B := B) (C := C) z = prodRingEquiv (p := p) z :=
  rfl

/-- The underlying function of `prodHomeomorph.symm` agrees with `prodRingEquiv.symm`. -/
@[simp]
theorem coe_prodHomeomorph_symm :
    ⇑(prodHomeomorph (p := p) (B := B) (C := C)).symm =
      ⇑(prodRingEquiv (p := p) (B := B) (C := C)).symm :=
  rfl

/-- Evaluating `prodHomeomorph.symm` at `xy` agrees with `prodRingEquiv.symm xy`. -/
@[grind =]
theorem prodHomeomorph_symm_apply (xy : uniformTilt p B × uniformTilt p C) :
    (prodHomeomorph (p := p) (B := B) (C := C)).symm xy = (prodRingEquiv (p := p)).symm xy :=
  rfl

/-- Canonical ring isomorphism identifying the integral tilt of a product subring `Bplus.prod Cplus`
with `plusSubring p hB × plusSubring p hC`, defaulting the product integrality proof to
`hB.prod hC`. -/
@[expose]
noncomputable def plusSubringProdEquiv {Bplus : Subring B} {Cplus : Subring C}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : IsRingOfIntegralElements (Bplus.prod Cplus) := hB.prod hC) :
    plusSubring p hBC ≃+* plusSubring p hB × plusSubring p hC :=
  ((prodRingEquiv (p := p)).restrict (plusSubring p hBC)
      ((plusSubring p hB).prod (plusSubring p hC)) fun z ↦ by
        simp only [mem_plusSubring_iff_coeff_zero, Subring.mem_prod, fst_prodRingEquiv,
          snd_prodRingEquiv, coeff_map, RingHom.coe_fst, RingHom.coe_snd]).trans
    (Subring.prodEquiv (plusSubring p hB) (plusSubring p hC))

/-- Coercing the first component of `plusSubringProdEquiv` to `uniformTilt p B` agrees with
projection via `RingHom.fst B C`. -/
@[simp, grind =]
theorem coe_fst_plusSubringProdEquiv {Bplus : Subring B} {Cplus : Subring C}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : IsRingOfIntegralElements (Bplus.prod Cplus)) (z : plusSubring p hBC) :
    ((plusSubringProdEquiv hB hC hBC z).1 : uniformTilt p B) =
      map (p := p) (RingHom.fst B C) (by rw [RingHom.coe_fst]; exact continuous_fst) z :=
  rfl

/-- Coercing the second component of `plusSubringProdEquiv` to `uniformTilt p C` agrees with
projection via `RingHom.snd B C`. -/
@[simp, grind =]
theorem coe_snd_plusSubringProdEquiv {Bplus : Subring B} {Cplus : Subring C}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : IsRingOfIntegralElements (Bplus.prod Cplus)) (z : plusSubring p hBC) :
    ((plusSubringProdEquiv hB hC hBC z).2 : uniformTilt p C) =
      map (p := p) (RingHom.snd B C) (by rw [RingHom.coe_snd]; exact continuous_snd) z :=
  rfl

/-- Coercing `(plusSubringProdEquiv ...).symm xy` to `uniformTilt p (B × C)` agrees with
`prodRingEquiv.symm (xy.1, xy.2)`. -/
@[simp, grind =]
theorem coe_plusSubringProdEquiv_symm {Bplus : Subring B} {Cplus : Subring C}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus)
    (hBC : IsRingOfIntegralElements (Bplus.prod Cplus))
    (xy : plusSubring p hB × plusSubring p hC) :
    ((plusSubringProdEquiv hB hC hBC).symm xy : uniformTilt p (B × C)) =
      (prodRingEquiv (p := p)).symm (xy.1, xy.2) :=
  rfl

end Prod

end uniformTilt

/-! ### Transport, spectral gauge invariance, and binary products on `PseudoUniformizerRoots` -/

namespace PseudoUniformizerRoots

open TauCeti.Perfectoid.PseudoUniformizerRoots

section MapEquiv

variable {p : ℕ} {R S : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
  [CommRing S] [TopologicalSpace S] [NonarchimedeanRing S]

/-- Forward transport of a compatible pseudouniformizer root system along a topological ring
isomorphism `e : R ≃+* S`. -/
@[expose]
def mapOfRingEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) : PseudoUniformizerRoots p S :=
  ofPowerBounded
    (Perfection.mapMonoidHom p ((powerBoundedSubringEquiv e he he_symm) :
      powerBoundedSubring R →* powerBoundedSubring S) ϖ.rootsPB)
    (by
      rw [Perfection.coeffMonoidHom_mapMonoidHom, MonoidHom.coe_ofClass, coeffMonoidHom_rootsPB,
        powerBoundedSubringEquiv_apply, coe_rootPB]
      exact ϖ.isPseudoUniformizer_root_zero.map he)
    (by
      rw [Perfection.coeffMonoidHom_mapMonoidHom, MonoidHom.coe_ofClass, coeffMonoidHom_rootsPB]
      simpa only [map_pow, map_natCast] using
        map_dvd (powerBoundedSubringEquiv e he he_symm) (ϖ.rootPB_pow_dvd 0))

/-- The `n`-th root of `mapOfRingEquiv e he he_symm ϖ` is `e (ϖ.root n)`. -/
@[simp, grind =]
theorem root_mapOfRingEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) (n : ℕ) :
    (mapOfRingEquiv e he he_symm ϖ).root n = e (ϖ.root n) := by
  simp only [mapOfRingEquiv, root_ofPowerBounded, Perfection.coeffMonoidHom_mapMonoidHom,
    MonoidHom.coe_ofClass, coeffMonoidHom_rootsPB, powerBoundedSubringEquiv_apply, coe_rootPB]

/-- Coordinatewise application of a topological ring isomorphism `e : R ≃+* S` defines an
equivalence between pseudouniformizers with compatible `p`-power roots in `R` and in `S`. -/
@[expose]
def mapEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm) :
    PseudoUniformizerRoots p R ≃ PseudoUniformizerRoots p S where
  toFun := mapOfRingEquiv e he he_symm
  invFun := mapOfRingEquiv e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he)
  left_inv ϖ := ext fun n ↦ by simp only [root_mapOfRingEquiv, RingEquiv.symm_apply_apply]
  right_inv ϖ := ext fun n ↦ by simp only [root_mapOfRingEquiv, RingEquiv.apply_symm_apply]

/-- Underlying function of `PaperLib.Perfectoid.PseudoUniformizerRoots.mapEquiv`. -/
theorem mapEquiv_def (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm) :
    ⇑(mapEquiv (p := p) e he he_symm) = mapOfRingEquiv e he he_symm :=
  rfl

/-- The `n`-th root of `mapEquiv e ... ϖ` is `e (ϖ.root n)`. -/
@[simp, grind =]
theorem root_mapEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) (n : ℕ) :
    (mapEquiv e he he_symm ϖ).root n = e (ϖ.root n) :=
  root_mapOfRingEquiv e he he_symm ϖ n

/-- Tilting root systems commutes with taking the inverse of a topological ring isomorphism. -/
@[simp, grind =]
theorem mapEquiv_symm (e : R ≃+* S) (he_symm : Continuous e.symm)
    (he_ss : Continuous e.symm.symm) :
    mapEquiv (p := p) e.symm he_symm he_ss =
      (mapEquiv (p := p) e (by rw [← RingEquiv.symm_symm e]; exact he_ss) he_symm).symm :=
  rfl

/-- The `n`-th root of `(mapEquiv e ...).symm ϖ` is `e.symm (ϖ.root n)`. -/
@[simp, grind =]
theorem root_mapEquiv_symm (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p S) (n : ℕ) :
    ((mapEquiv e he he_symm).symm ϖ).root n = e.symm (ϖ.root n) :=
  root_mapOfRingEquiv e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he) ϖ n

/-- Applying `mapEquiv` to `RingEquiv.refl R` yields the identity equivalence on
`PseudoUniformizerRoots p R`. -/
@[simp, grind =]
theorem mapEquiv_refl
    (he : Continuous (RingEquiv.refl R) := by rw [RingEquiv.coe_refl]; exact continuous_id)
    (he_symm : Continuous (RingEquiv.refl R).symm := by
      rw [RingEquiv.symm_refl, RingEquiv.coe_refl]; exact continuous_id) :
    mapEquiv (p := p) (RingEquiv.refl R) he he_symm =
      Equiv.refl (PseudoUniformizerRoots p R) :=
  Equiv.ext fun ϖ ↦ ext fun n ↦ root_mapEquiv (RingEquiv.refl R) he he_symm ϖ n

/-- Transporting a root system via `mapEquiv e` sends `ϖ.zpow m n` to `e (ϖ.zpow m n)`. -/
@[simp, grind =]
theorem coe_zpow_mapEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) (m : ℤ) (n : ℕ) :
    ((mapEquiv e he he_symm ϖ).zpow m n : S) = e (ϖ.zpow m n : R) := by
  have hu : Units.map (e : R →* S) (ϖ.unitRoot n) = (mapEquiv e he he_symm ϖ).unitRoot n := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, coe_unitRoot, root_mapEquiv]
  have heq := congrArg Units.val (congrArg (fun u : Sˣ ↦ u ^ m) hu)
  simpa only [zpow_def, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass] using heq.symm

/-- Transporting a root system via `(mapEquiv e).symm` sends `ϖ.zpow m n` to `e.symm (ϖ.zpow m n)`.
-/
@[simp, grind =]
theorem coe_zpow_mapEquiv_symm (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p S) (m : ℤ) (n : ℕ) :
    (((mapEquiv e he he_symm).symm ϖ).zpow m n : R) = e.symm (ϖ.zpow m n : S) := by
  rw [← mapEquiv_symm e he_symm (by rw [RingEquiv.symm_symm e]; exact he)]
  exact coe_zpow_mapEquiv e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he) ϖ m n

end MapEquiv

section MapEquivTrans

variable {p : ℕ} {R S T : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
  [CommRing S] [TopologicalSpace S] [NonarchimedeanRing S]
  [CommRing T] [TopologicalSpace T] [NonarchimedeanRing T]

/-- Composition of `mapEquiv` matches composition of topological ring isomorphisms. -/
@[simp, grind =]
theorem mapEquiv_trans (e₁ : R ≃+* S) (he₁ : Continuous e₁) (he₁_symm : Continuous e₁.symm)
    (e₂ : S ≃+* T) (he₂ : Continuous e₂) (he₂_symm : Continuous e₂.symm) :
    (mapEquiv (p := p) e₁ he₁ he₁_symm).trans (mapEquiv e₂ he₂ he₂_symm) =
      mapEquiv (e₁.trans e₂)
        (by rw [RingEquiv.coe_trans]; exact he₂.comp he₁)
        (by rw [RingEquiv.symm_trans, RingEquiv.coe_trans]; exact he₁_symm.comp he₂_symm) :=
  Equiv.ext fun ϖ ↦ ext fun n ↦
    (root_mapEquiv e₂ he₂ he₂_symm (mapEquiv e₁ he₁ he₁_symm ϖ) n).trans <|
      ((congrArg e₂ (root_mapEquiv e₁ he₁ he₁_symm ϖ n)).trans
        (root_mapEquiv (e₁.trans e₂) _ _ ϖ n).symm)

end MapEquivTrans

section GaugeMapEquiv

variable {p : ℕ} {R S : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [IsHuberRing R] [IsUniform R] [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [IsHuberRing S] [IsUniform S]

private theorem gauge_mapEquiv_le (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) (x : R) :
    (mapEquiv e he he_symm ϖ).gauge (e x) ≤ ϖ.gauge x := by
  rw [gauge_eq_spectralSeminorm, gauge_eq_spectralSeminorm]
  refine spectralSeminorm_map_le ϖ.normDatum (mapEquiv e he he_symm ϖ).normDatum e.toRingHom
    (fun y hy ↦ ?_) (by simp) (by rw [normDatum_radius, normDatum_radius]) x
  rw [normDatum_ringOfDefinition, mem_powerBoundedSubring] at hy ⊢
  exact (isPowerBounded_ringEquiv_iff e he he_symm).mpr hy

/-- Spectral gauge invariance under a topological ring isomorphism `e : R ≃+* S` between uniform
Huber rings: transporting a compatible pseudouniformizer root system `ϖ` along `e` preserves the
spectral gauge of every element `x ∈ R`. -/
@[simp, grind =]
theorem gauge_mapEquiv (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p R) (x : R) :
    (mapEquiv e he he_symm ϖ).gauge (e x) = ϖ.gauge x := by
  refine le_antisymm (gauge_mapEquiv_le e he he_symm ϖ x) ?_
  have hinv := gauge_mapEquiv_le e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he)
    (mapEquiv e he he_symm ϖ) (e x)
  have hmap : mapEquiv e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he)
      (mapEquiv e he he_symm ϖ) = ϖ :=
    (mapEquiv e he he_symm).symm_apply_apply ϖ
  rwa [hmap, RingEquiv.symm_apply_apply] at hinv

/-- Spectral gauge invariance under the inverse equivalence `(mapEquiv e).symm`. -/
@[simp, grind =]
theorem gauge_mapEquiv_symm (e : R ≃+* S) (he : Continuous e) (he_symm : Continuous e.symm)
    (ϖ : PseudoUniformizerRoots p S) (y : S) :
    ((mapEquiv e he he_symm).symm ϖ).gauge (e.symm y) = ϖ.gauge y := by
  rw [← mapEquiv_symm e he_symm (by rw [RingEquiv.symm_symm e]; exact he)]
  exact gauge_mapEquiv e.symm he_symm (by rw [RingEquiv.symm_symm e]; exact he) ϖ y

end GaugeMapEquiv

section Prod

variable {p : ℕ} {R S : Type*} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
  [CommRing S] [TopologicalSpace S] [NonarchimedeanRing S]

/-- Coordinatewise pairing of pseudouniformizers with compatible `p`-power roots in nonarchimedean
commutative topological rings `R` and `S` produces a pseudouniformizer with compatible `p`-power
roots in the product topological ring `R × S`. -/
@[expose]
def prod (ϖR : PseudoUniformizerRoots p R) (ϖS : PseudoUniformizerRoots p S) :
    PseudoUniformizerRoots p (R × S) :=
  let ψ : Perfection (powerBoundedSubring (R × S)) p :=
    ⟨fun n ↦ (powerBoundedSubringProdEquiv R S).symm (ϖR.rootPB n, ϖS.rootPB n),
      fun n ↦ by rw [← map_pow, Prod.pow_def, ϖR.rootPB_succ_pow, ϖS.rootPB_succ_pow]⟩
  ofPowerBounded ψ
    (isPseudoUniformizer_prod_iff.mpr
      ⟨by simpa [ψ] using ϖR.isPseudoUniformizer_root_zero,
        by simpa [ψ] using ϖS.isPseudoUniformizer_root_zero⟩)
    (dvd_iff_powerBoundedSubringProdEquiv.mpr
      ⟨by simpa [ψ] using ϖR.rootPB_pow_dvd 0, by simpa [ψ] using ϖS.rootPB_pow_dvd 0⟩)

/-- The `n`-th root of the product root system `prod ϖR ϖS` is `(ϖR.root n, ϖS.root n)`. -/
@[simp, grind =]
theorem root_prod (ϖR : PseudoUniformizerRoots p R) (ϖS : PseudoUniformizerRoots p S) (n : ℕ) :
    (prod ϖR ϖS).root n = (ϖR.root n, ϖS.root n) := by
  refine (root_ofPowerBounded _ _ _ n).trans ?_
  simp only [Perfection.coeffMonoidHom_mk, coe_powerBoundedSubringProdEquiv_symm, coe_rootPB]

end Prod

end PseudoUniformizerRoots

/-! ### Nontrivial `p`-adic witness on `ℂ_[p]` and `ℂ_[p] × ℂ_[p]` -/

section PadicComplexWitness

variable (p : ℕ) [Fact p.Prime]

/-- Section-local `Fact` witness that `(p : ℂ_[p])` is topologically nilpotent. -/
local instance instFactIsTopologicallyNilpotentPadicComplex :
    Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
  ⟨TauCeti.Perfectoid.IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩

/-- Section-local `Fact` witness that `(p : ℂ_[p] × ℂ_[p])` is topologically nilpotent. -/
local instance instFactIsTopologicallyNilpotentPadicComplexProd :
    Fact (IsTopologicallyNilpotent (p : ℂ_[p] × ℂ_[p])) :=
  ⟨isTopologicallyNilpotent_natCast_prod p Fact.out Fact.out⟩

/-- Nontrivial `p`-adic witness on `ℂ_[p]` and `ℂ_[p] × ℂ_[p]` exhibiting a nontrivial topological
ring isomorphism `uniformTilt p (ℂ_[p] × ℂ_[p]) ≃+* uniformTilt p ℂ_[p] × uniformTilt p ℂ_[p]`
together with a compatible pseudouniformizer root system `ϖ` on `ℂ_[p]` whose spectral gauge on `p`
lies strictly between `0` and `1` and is preserved under factor-swapping on `ℂ_[p] × ℂ_[p]`. -/
theorem nontrivial_uniformTilt_prod_and_gauge_padicComplex :
    Nontrivial ℂ_[p] ∧ Nontrivial (uniformTilt p (ℂ_[p] × ℂ_[p])) ∧
      ∃ (e : uniformTilt p (ℂ_[p] × ℂ_[p]) ≃+* uniformTilt p ℂ_[p] × uniformTilt p ℂ_[p])
        (ϖ : PseudoUniformizerRoots p ℂ_[p]),
        Continuous e ∧ Continuous e.symm ∧
        0 < ϖ.gauge (p : ℂ_[p]) ∧ ϖ.gauge (p : ℂ_[p]) < 1 ∧
        (PseudoUniformizerRoots.mapEquiv (RingEquiv.prodComm (R := ℂ_[p]) (S := ℂ_[p]))
          continuous_swap continuous_swap (PseudoUniformizerRoots.prod ϖ ϖ)).gauge
            ((p : ℂ_[p]), 0) =
          (PseudoUniformizerRoots.prod ϖ ϖ).gauge (0, (p : ℂ_[p])) := by
  have : IsUniform ℂ_[p] := TauCeti.Perfectoid.IsPerfectoidTateRing.isUniform p (R := ℂ_[p])
  obtain ⟨ϖ⟩ := TauCeti.Perfectoid.PseudoUniformizerRoots.nonempty (p := p) (R := ℂ_[p])
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_nilp : IsTopologicallyNilpotent (p : ℂ_[p]) :=
    TauCeti.Perfectoid.IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p
  have hg_pos : 0 < ϖ.gauge (p : ℂ_[p]) :=
    (apply_nonneg ϖ.gauge (p : ℂ_[p])).lt_of_ne' (ϖ.gauge_eq_zero_iff.not.mpr hp0)
  have hg_lt : ϖ.gauge (p : ℂ_[p]) < 1 := ϖ.gauge_lt_one_iff.mpr hp_nilp
  refine ⟨inferInstance, inferInstance, uniformTilt.prodRingEquiv, ϖ,
    uniformTilt.continuous_prodRingEquiv, uniformTilt.continuous_prodRingEquiv_symm,
    hg_pos, hg_lt, ?_⟩
  simpa using PseudoUniformizerRoots.gauge_mapEquiv
    (RingEquiv.prodComm (R := ℂ_[p]) (S := ℂ_[p])) continuous_swap continuous_swap
    (PseudoUniformizerRoots.prod ϖ ϖ) (0, (p : ℂ_[p]))

end PadicComplexWitness

end PaperLib.Perfectoid
