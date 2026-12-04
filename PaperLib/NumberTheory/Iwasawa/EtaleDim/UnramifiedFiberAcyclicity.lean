/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.EtaleDim.ClosedFiberSplit
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.GenericPointPush
import PaperLib.FieldTheory.GaloisCohomology.FiniteField
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

/-!
# Closed-Fiber Acyclicity of Maximal $S$-Ramified Covers

For a number field `F`, an odd prime `ℓ`, and a set `S` of finite places of `F` containing all
places above `ℓ`, let `R_∞ := sMaximalIntegralClosure F S S` and `A_v := closedFiberRing F S v`.
Using clopen splitting and pushforward exactness from `ClosedFiberSplit`, `cd(G_{k_v}) ≤ 1`, and
cyclotomic pro-`ℓ` residue-degree divisibility (Milne, *Arithmetic Duality Theorems*, Ch. II,
§§1--2; Neukirch--Schmidt--Wingberg, Ch. VIII), this module proves `H^{p+1}_ét(Spec A_v, ℤ/ℓ^m)=0`,
`H^{p+1}_ét(Spec R_∞, i_{v,*} ℤ/ℓ^m)=0`, and degree-1 vanishing for constant `ℤ` coefficients.
-/

public section
noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits Opposite
open NumberField IsDedekindDomain TauCeti
open scoped TensorProduct
open PaperLib.FieldTheory.GaloisCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.DedekindEtalePic PaperLib.NumberTheory.Iwasawa.UnramifiedPicVanish
  PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
  PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerVanish
open PaperLib.NumberTheory.Iwasawa.EtaleDim
open FieldEtaleGalois StrictHenselPush GenericPointVanishing GenericPointPush ClosedImmersionExact
  UnramifiedCoverDvr ClosedFiberSplit
universe u
variable {F : Type u} [Field F] [NumberField F]
/-! ### Section 1: Orbit Coboundaries and Lifting the Exponent -/
section OrbitDivisibility

private theorem exists_coboundary_of_orbit_sum_zero {X : Type*} [Finite X] (φ : Equiv.Perm X)
    {G : Type*} [AddCommGroup G] (g : X → G)
    (hsum : ∀ x : X, ∑ i ∈ Finset.range (Function.minimalPeriod φ x), g (φ^[i] x) = 0) :
    ∃ h : X → G, ∀ x : X, h (φ x) - h x = g x := by
  classical
  let orb (x : X) : Set X := { y | ∃ k : ℕ, φ^[k] x = y }
  have horb_symm {x y : X} (h : y ∈ orb x) : x ∈ orb y := by
    obtain ⟨k, rfl⟩ := h; let m := Function.minimalPeriod φ x
    have hp : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts x)
    have hmod : (m - k % m + k) % m = 0 := by
      have := Nat.mod_lt k hp; have := (Nat.div_add_mod k m).symm
      rw [show m - k % m + k = m * (k / m + 1) by rw [Nat.mul_add, mul_one]; omega,
        Nat.mul_mod_right]
    exact ⟨m - k % m, by rw [← Function.iterate_add_apply,
      ← Function.iterate_mod_minimalPeriod_eq, hmod]; rfl⟩
  have horb_trans {x y z : X} (h1 : y ∈ orb x) (h2 : z ∈ orb y) : z ∈ orb x := by
    obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, rfl⟩ := h2
    exact ⟨k₂ + k₁, Function.iterate_add_apply _ _ _ _⟩
  let r (x : X) : X := Classical.choose (⟨x, ⟨0, rfl⟩⟩ : ∃ y, y ∈ orb x)
  have hr_eq {x y : X} (h : y ∈ orb x) : r x = r y := by
    have hset : orb x = orb y := Set.ext fun _ ↦ ⟨horb_trans (horb_symm h), horb_trans h⟩
    dsimp only [r]; simp_rw [hset]
  have hpos (x : X) : ∃ k : ℕ, φ^[k] (r x) = x :=
    horb_symm (Classical.choose_spec (⟨x, ⟨0, rfl⟩⟩ : ∃ y, y ∈ orb x))
  let idx (x : X) : ℕ := Nat.find (hpos x)
  have hidx_spec (x : X) : φ^[idx x] (r x) = x := Nat.find_spec (hpos x)
  have hidx_lt (x : X) : idx x < Function.minimalPeriod φ (r x) := by
    by_contra hge
    have hm := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts (r x))
    exact Nat.find_min (hpos x) (lt_of_lt_of_le (Nat.mod_lt _ hm) (not_lt.mp hge))
      ((Function.iterate_mod_minimalPeriod_eq (f := φ) (x := r x) (n := idx x)).trans (hidx_spec x))
  refine ⟨fun x ↦ ∑ i ∈ Finset.range (idx x), g (φ^[i] (r x)), fun x ↦ ?_⟩
  have hrx : r (φ x) = r x := (hr_eq ⟨1, rfl⟩).symm
  have hstep : φ^[idx x + 1] (r x) = φ x := by rw [Function.iterate_succ_apply', hidx_spec x]
  dsimp only; rw [hrx]
  by_cases hwrap : idx x + 1 = Function.minimalPeriod φ (r x)
  · have hidx_phi : idx (φ x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hpos (φ x)) (by
      rw [hrx, ← hstep, hwrap, Function.iterate_minimalPeriod]; rfl))
    rw [hidx_phi, Finset.range_zero, Finset.sum_empty, zero_sub]
    have htot := hsum (r x); rw [← hwrap, Finset.sum_range_succ, hidx_spec x] at htot
    exact (eq_neg_of_add_eq_zero_right htot).symm
  · have hlt' : idx x + 1 < Function.minimalPeriod φ (r x) :=
      lt_of_le_of_ne (Nat.succ_le_of_lt (hidx_lt x)) hwrap
    have hidx_phi : idx (φ x) = idx x + 1 := le_antisymm
      (Nat.find_min' (hpos (φ x)) (by rw [hrx]; exact hstep)) (by
        by_contra hlt2
        have := (Function.iterate_injOn_Iio_minimalPeriod (f := φ) (x := r x))
          (lt_trans (not_le.mp hlt2) hlt') hlt'
          (by dsimp only; rw [← hrx, hidx_spec (φ x), hrx, hstep])
        omega)
    rw [hidx_phi, Finset.sum_range_succ, hidx_spec x, add_sub_cancel_left]
private theorem orbit_sum_mul_minimalPeriod {α R : Type*} [Ring R] (φ : Equiv.Perm α)
    (c : α → R) (x : α) (k_idx : ℕ) :
    ∑ i ∈ Finset.range (k_idx * Function.minimalPeriod φ x), c (φ^[i] x) =
      (k_idx : R) * ∑ r ∈ Finset.range (Function.minimalPeriod φ x), c (φ^[r] x) := by
  induction k_idx with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_comm, Function.iterate_add_apply, mul_comm, Function.iterate_mul,
      Function.IsFixedPt.iterate Function.iterate_minimalPeriod]
private theorem pow_dvd_of_pow_dvd_pow_sub_one {ℓ a d m N : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (ha : 2 ≤ a) (hd : 1 ≤ d) (hdiv : ℓ ∣ a - 1) (hN : m + multiplicity ℓ (a - 1) ≤ N)
    (hpow : ℓ ^ N ∣ a ^ d - 1) : ℓ ^ m ∣ d := by
  have hgeom (b k : ℕ) (hb : 1 ≤ b) : b ^ k - 1 = (b - 1) * ∑ i ∈ Finset.range k, b ^ i := by
    symm; zify [Nat.one_le_pow k b hb, hb]; linarith [mul_geom_sum (b : ℤ) k]
  have hv_step {b : ℕ} (hb : 2 ≤ b) (hdb : ℓ ∣ b - 1) :
      multiplicity ℓ (b ^ ℓ - 1) ≤ multiplicity ℓ (b - 1) + 1 := by
    let t := b - 1; let R := ZMod (ℓ ^ 2); have hb_eq : b = 1 + t := by omega
    have hS_ne : ∑ i ∈ Finset.range ℓ, b ^ i ≠ 0 := ne_of_gt
      (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.mpr hℓ.out.pos, by simp⟩)
    rw [hgeom b ℓ (by omega), Nat.multiplicity_mul (by omega : t ≠ 0) hS_ne]
    suffices multiplicity ℓ (∑ i ∈ Finset.range ℓ, b ^ i) < 2 by dsimp only [t]; omega
    by_contra hge2
    have h0 : ((∑ i ∈ Finset.range ℓ, b ^ i : ℕ) : R) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      ((multiplicity_dvd_iff_le hS_ne).mpr (not_lt.mp hge2))
    have ht2 : (t : R) ^ 2 = 0 := by
      obtain ⟨c, hc⟩ := hdb; rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff (t ^ 2) (ℓ ^ 2)).mpr ⟨c ^ 2, by dsimp only [t]; rw [hc]; ring⟩
    have hbi (i : ℕ) : (b : R) ^ i = 1 + (i : R) * (t : R) := by
      induction i with | zero => simp | succ k ih =>
        rw [pow_succ (b : R) k, ih, hb_eq, Nat.cast_add, Nat.cast_one,
          show (1 + (k : R) * t) * (1 + t) = 1 + ((k : R) + 1) * t + (k : R) * (t : R) ^ 2 by ring,
          ht2, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have htri : (∑ i ∈ Finset.range ℓ, (i : R)) * (t : R) = 0 := by
      obtain ⟨u, hu⟩ := (hℓ.out.coprime_iff_not_dvd.mpr fun h ↦
        hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp h)).dvd_of_dvd_mul_left
          (by rw [show 2 * ∑ i ∈ Finset.range ℓ, i = ℓ * (ℓ - 1) by
            have := Finset.sum_range_id_mul_two ℓ; omega]; exact dvd_mul_right ℓ _)
      obtain ⟨c, hc⟩ := hdb; simpa [R] using (ZMod.natCast_eq_zero_iff _ (ℓ ^ 2)).mpr
        (⟨u * c, by dsimp only [t]; rw [hu, hc]; ring⟩ : ℓ ^ 2 ∣ (∑ i ∈ Finset.range ℓ, i) * t)
    push_cast at h0
    simp_rw [hbi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, htri, add_zero] at h0
    have := Nat.le_of_dvd hℓ.out.pos ((ZMod.natCast_eq_zero_iff ℓ (ℓ ^ 2)).mp h0)
    nlinarith [hℓ.out.two_le]
  have hv_coprime {b k : ℕ} (hb : 2 ≤ b) (hdb : ℓ ∣ b - 1) (hnk : ¬ ℓ ∣ k) (hk : 1 ≤ k) :
      multiplicity ℓ (b ^ k - 1) = multiplicity ℓ (b - 1) := by
    have hS_ne : ∑ i ∈ Finset.range k, b ^ i ≠ 0 := ne_of_gt (Finset.sum_pos'
      (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.mpr hk, by simp⟩)
    have hndvd : ¬ ℓ ∣ ∑ i ∈ Finset.range k, b ^ i := fun hdS ↦ by
      have hb1 : (b : ZMod ℓ) = 1 := by
        have h0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdb
        rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, sub_eq_zero] at h0
      exact hnk ((ZMod.natCast_eq_zero_iff k ℓ).mp
        ((by push_cast; simp [hb1] : ((∑ i ∈ Finset.range k, b ^ i : ℕ) : ZMod ℓ) = k) ▸
          (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdS))
    rw [hgeom b k (by omega), Nat.multiplicity_mul (by omega) hS_ne,
      multiplicity_eq_zero_of_not_dvd hndvd, add_zero]
  have hv_all {r k : ℕ} (hnk : ¬ ℓ ∣ k) (hk : 1 ≤ k) :
      multiplicity ℓ (a ^ (ℓ ^ r * k) - 1) ≤ multiplicity ℓ (a - 1) + r := by
    induction r with
    | zero => rw [pow_zero, one_mul, add_zero]; exact (hv_coprime ha hdiv hnk hk).le
    | succ r ih =>
      have hpow_ge : 2 ≤ a ^ (ℓ ^ r * k) := (ha.trans (pow_one a).symm.le).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_pos (pow_pos hℓ.out.pos r) hk))
      rw [show a ^ (ℓ ^ (r + 1) * k) = (a ^ (ℓ ^ r * k)) ^ ℓ by rw [← pow_mul]; congr 1; ring]
      exact (hv_step hpow_ge (hdiv.trans ⟨∑ i ∈ Finset.range (ℓ ^ r * k), a ^ i,
        hgeom a _ (by omega)⟩)).trans (by omega)
  let r := multiplicity ℓ d; obtain ⟨k, hk_eq⟩ := pow_multiplicity_dvd ℓ d
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk_eq; omega
  have hnk : ¬ ℓ ∣ k := fun ⟨c, hc⟩ ↦ Nat.not_succ_le_self r <|
    (multiplicity_dvd_iff_le (by omega : d ≠ 0)).mp ⟨c, by rw [hk_eq, hc, pow_succ]; ring⟩
  have h2ad : 2 ≤ a ^ d := (ha.trans (pow_one a).symm.le).trans (Nat.pow_le_pow_right (by omega) hd)
  have hNle := ((multiplicity_dvd_iff_le (by omega : a ^ d - 1 ≠ 0)).mp hpow).trans
    (hk_eq ▸ hv_all hnk hk_pos)
  exact (pow_dvd_pow ℓ (by omega : m ≤ r)).trans (hk_eq ▸ dvd_mul_right (ℓ ^ r) k)

end OrbitDivisibility

/-! ### Section 2: Closed-Fiber Acyclicity for `ℤ/ℓ^m` -/

section ClosedFiberAcyclicity

private def frobInvPerm {k B : Type u} [Field k] [Finite k] [CommRing B] [Algebra k B] :
    Equiv.Perm (B →ₐ[k] SeparableClosure k) where
  toFun τ := ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ
  invFun τ := (absoluteFrobenius k).toAlgHom.comp τ
  left_inv τ := AlgHom.ext fun b ↦ (absoluteFrobenius k).apply_symm_apply (τ b)
  right_inv τ := AlgHom.ext fun b ↦ (absoluteFrobenius k).symm_apply_apply (τ b)
private def tensorMapRingHom {k A B C D : Type u} [Field k] [CommRing A] [Field B] [CommRing C]
    [Field D] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : A →ₐ[k] C) (g : B →ₐ[k] D) : A ⊗[k] B →+* C ⊗[k] D :=
  (Algebra.TensorProduct.map f g).toRingHom
private theorem eqToHom_comp_eq {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (hX : X = X)
    (hY : Y = Y) : eqToHom hX ≫ f ≫ eqToHom hY = f := by simp
private def mkZHom {C : AddCommGrpCat.{u}} (a : C) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ C :=
  AddCommGrpCat.ofHom ({ toFun := fun k ↦ k.down • a, map_zero' := by simp
                         map_add' := fun _ _ ↦ by simp [add_zsmul] } : ULift.{u} ℤ →+ C)
private def constSheafSec (R : Type u) [CommRing R] (X : AddCommGrpCat.{u})
    (U : (specScheme R).Etale) (a : X) :
    ((constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).obj X).obj.obj (op U) :=
  ((CategoryTheory.toSheafify (specScheme R).smallEtaleTopology ((Functor.const _).obj X)).app
    (op U)).hom a
private theorem constSheafSec_map {R : Type u} [CommRing R] (X : AddCommGrpCat.{u})
    {U V : (specScheme R).Etale} (g : V ⟶ U) (a : X) :
    (((constantSheaf (specScheme R).smallEtaleTopology AddCommGrpCat.{u}).obj X).obj.map g.op).hom
      (constSheafSec R X U a) = constSheafSec R X V a :=
  (ConcreteCategory.congr_hom ((CategoryTheory.toSheafify (specScheme R).smallEtaleTopology
    ((Functor.const _).obj X)).naturality g.op) a).symm
private theorem eq_zero_of_constSheafSec_eq_zero {R : Type u} [CommRing R] (X : AddCommGrpCat.{u})
    (U : (specScheme R).Etale) (hU : Nonempty U.left) (a : X)
    (ha : constSheafSec R X U a = 0) : a = 0 := by
  let η := CategoryTheory.toSheafify (specScheme R).smallEtaleTopology ((Functor.const _).obj X)
  have hS := Presheaf.equalizerSieve_mem (specScheme R).smallEtaleTopology η (x := a) (y := 0)
    (by simpa [constSheafSec, η] using ha)
  obtain ⟨_, _, _, hmem, _⟩ := (mem_smallEtaleTopology_iff _).mp hS hU.some; exact hmem
private theorem nsmul_eq_zero_constZMod (R : Type u) [CommRing R] (n : ℕ)
    (U : (specScheme R).Etale) (s : (constZMod R n).obj.obj (op U)) : n • s = 0 := by
  let η := CategoryTheory.toSheafify (specScheme R).smallEtaleTopology
    ((Functor.const ((specScheme R).Etaleᵒᵖ)).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))))
  have hEq : mkZHom (n • s) = mkZHom (0 : (constZMod R n).obj.obj (op U)) :=
    ((constZMod R n).property (AddCommGrpCat.of (ULift.{u} ℤ)) _
      (Presheaf.imageSieve_mem _ η s)).isSeparatedFor.ext fun V g ⟨⟨a⟩, ha⟩ ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ by
        have ha' : (η.app (op V)).hom ⟨a⟩ = ((constZMod R n).obj.map g.op).hom s := ha
        have hzero : n • ((constZMod R n).obj.map g.op).hom s = 0 := by
          rw [← ha']; change n • (η.app (op V)).hom ⟨a⟩ = 0; rw [← map_nsmul,
            show n • (⟨a⟩ : ULift.{u} (ZMod n)) = 0 by
              ext; change n • a = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul], map_zero]
        change ((constZMod R n).obj.map g.op).hom (k.down • (n • s)) =
          ((constZMod R n).obj.map g.op).hom (k.down • 0)
        rw [map_zsmul, map_nsmul, hzero, smul_zero, smul_zero, map_zero])
  simpa [mkZHom] using ConcreteCategory.congr_hom hEq ⟨1⟩
private def layerSIntInc (S : Set (HeightOneSpectrum (𝓞 F)))
    {L₁ L₂ : UnramifiedSepLayer F S} (h : L₁.field ≤ L₂.field) :
    layerSInt F S L₁ →+* layerSInt F S L₂ :=
  let _ : NumberField L₁.field := instNumberFieldUnramifiedSepLayer L₁
  let _ : NumberField L₂.field := instNumberFieldUnramifiedSepLayer L₂
  let _ : Algebra L₁.field L₂.field := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower F L₁.field L₂.field := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  { toFun := fun x ↦ ⟨IntermediateField.inclusion h x.1, fun w hw ↦
      val_algMap_le_one (x.2 (w.under (𝓞 L₁.field)) (by
        change (w.under (𝓞 L₁.field)).under (𝓞 F) ∉ S
        rwa [show (w.under (𝓞 L₁.field)).under (𝓞 F) = w.under (𝓞 F) from
          HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)]))⟩
    map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl
    map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
private theorem minimalPeriod_frobInv_eq_finrank {k B W : Type u} [Field k] [Finite k]
    [CommRing B] [Algebra k B] [DecidableEq W] (K : W → Type u)
    [∀ u, Field (K u)] [∀ u, Finite (K u)] [∀ u, Algebra k (K u)]
    (ePi : B ≃ₐ[k] ∀ u : W, K u) (hfinHom : Finite (B →ₐ[k] SeparableClosure k))
    (τ : B →ₐ[k] SeparableClosure k) (w : W) (hτw : τ (ePi.symm (Pi.single w 1)) = 1) :
    Nat.card (K w) = Nat.card k ^ Function.minimalPeriod (frobInvPerm (k := k) (B := B)) τ := by
  classical
  let φ := frobInvPerm (k := k) (B := B)
  let _ : Fintype k := Fintype.ofFinite k; let _ : Fintype (K w) := Fintype.ofFinite (K w)
  let σ : K w →+* SeparableClosure k :=
    { toFun := fun y ↦ τ (ePi.symm (Pi.single w y)), map_one' := hτw
      map_mul' := fun _ _ ↦ by
        rw [← map_mul, ← map_mul]; congr 2; funext u
        by_cases h : u = w; · { subst h; simp }; · simp [h]
      map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
      map_add' := fun _ _ ↦ by
        rw [← map_add, ← map_add]; congr 2; funext u
        by_cases h : u = w; · { subst h; simp }; · simp [h] }
  have hτ_eq (b : B) : τ b = σ (ePi b w) := by
    have hy : Pi.single w (ePi b w) = ePi b * Pi.single w 1 := by
      funext u; by_cases h : u = w; · { subst h; simp }; · simp [h]
    change τ b = τ (ePi.symm (Pi.single w (ePi b w)))
    rw [hy, map_mul, map_mul, hτw, mul_one, ePi.symm_apply_apply]
  have hiter (n : ℕ) (b : B) : (φ^[n] τ) b = ((absoluteFrobenius k)⁻¹ ^ n) (τ b) := by
    induction n generalizing b with | zero => rfl | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply]
      exact congrArg (⇑((absoluteFrobenius k)⁻¹)) (ih b)
  have hfix_iff (n : ℕ) : φ^[n] τ = τ ↔ ∀ x : K w, x ^ (Nat.card k ^ n) = x := by
    constructor
    · intro h x
      have hx : ((absoluteFrobenius k)⁻¹ ^ n) (σ x) = σ x := by
        have h1 := congrArg (fun ψ : B →ₐ[k] SeparableClosure k ↦ ψ (ePi.symm (Pi.single w x))) h
        rw [hiter n] at h1; simpa [hτ_eq] using h1
      have h2 := congrArg (absoluteFrobenius k ^ n) hx
      rw [← AlgEquiv.mul_apply, inv_pow, mul_inv_cancel, AlgEquiv.one_apply,
        absoluteFrobenius_pow_apply, ← map_pow] at h2
      exact σ.injective h2.symm
    · intro hx; apply AlgHom.ext; intro b; rw [hiter n, hτ_eq b]
      have h2 := congrArg ((absoluteFrobenius k)⁻¹ ^ n) (show (absoluteFrobenius k ^ n)
        (σ (ePi b w)) = σ (ePi b w) by rw [absoluteFrobenius_pow_apply, ← map_pow, hx])
      rw [← AlgEquiv.mul_apply, inv_pow, inv_mul_cancel, AlgEquiv.one_apply] at h2
      rw [inv_pow]; exact h2.symm
  let d := Module.finrank k (K w); let m := Function.minimalPeriod φ τ
  have hcard : Nat.card (K w) = Nat.card k ^ d := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank
  have hdiv : m ∣ d := Function.IsPeriodicPt.minimalPeriod_dvd <| (hfix_iff d).mpr fun x ↦ by
    rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  have hq_gt : 1 < Nat.card k := Finite.one_lt_card
  have hqm_gt : 1 < Nat.card k ^ m := one_lt_pow₀ hq_gt
    (Nat.ne_of_gt (Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts τ)))
  let P : Polynomial (K w) := Polynomial.X ^ (Nat.card k ^ m) - Polynomial.X
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : Polynomial (K w) ↦ f.coeff (Nat.card k ^ m)) h0
    have hne1 : 1 ≠ Fintype.card k ^ m := Nat.ne_of_lt (Nat.card_eq_fintype_card (α := k) ▸ hqm_gt)
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, hne1] at hc
  have hle_pow : Nat.card k ^ d ≤ Nat.card k ^ m := by
    rw [← hcard, Nat.card_eq_fintype_card]
    refine (Finset.card_le_card fun x _ ↦ Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP_ne).mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          (hfix_iff m).mp Function.iterate_minimalPeriod x, sub_self]))).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
            (Polynomial.natDegree_X_le.trans (by omega))))))
  exact hcard.trans (congrArg (Nat.card k ^ ·) (le_antisymm (Nat.le_of_dvd Module.finrank_pos hdiv)
    ((Nat.pow_le_pow_iff_right hq_gt).mp hle_pow)).symm)
private theorem pow_dvd_residue_card_sub_one_of_isPrimitiveRoot {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) {N : ℕ} (hN : 1 ≤ N)
    {ζ : L.field} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) (w : HeightOneSpectrum (layerSInt F S L))
    (hw : w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal) :
    ℓ ^ N ∣ Nat.card (layerSInt F S L ⧸ w.asIdeal) - 1 := by
  classical
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L; let RL := layerSInt F S L
  let ζR : RL := ⟨ζ, fun u _ ↦ by
    by_contra hgt; push Not at hgt
    exact ne_of_gt (one_lt_pow₀ hgt (pow_ne_zero N hℓ.out.ne_zero))
      (by rw [← map_pow, hζ.pow_eq_one, map_one])⟩
  let ξR : RL := ζR ^ (ℓ ^ (N - 1))
  have hξ_pow : ξR ^ ℓ = 1 := Subtype.ext <| by
    change (ζ ^ (ℓ ^ (N - 1))) ^ ℓ = 1
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hN, hζ.pow_eq_one]
  have hsum_zero : ∑ i ∈ Finset.range ℓ, ξR ^ i = 0 :=
    (mul_eq_zero.mp (by rw [mul_geom_sum, hξ_pow, sub_self] : (ξR - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr fun h1 ↦ not_le_of_gt (Nat.pow_lt_pow_right hℓ.out.one_lt (by omega))
        (Nat.le_of_dvd (pow_pos hℓ.out.pos _)
          (hζ.dvd_of_pow_eq_one (ℓ ^ (N - 1)) (congrArg Subtype.val h1))))
  let _ : Field (RL ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have : Finite (RL ⧸ w.asIdeal) :=
    finite_residueField_sInteger L.field (primesAbovePullback (E := L.field) S) w
  let _ : Fintype (RL ⧸ w.asIdeal) := Fintype.ofFinite _; let ζbar := Ideal.Quotient.mk w.asIdeal ζR
  have hξbar_ne : ζbar ^ (ℓ ^ (N - 1)) ≠ 1 := fun h1 ↦ by
    have hs : ∑ i ∈ Finset.range ℓ, (ζbar ^ (ℓ ^ (N - 1))) ^ i = 0 := by
      simpa [ζbar, ξR, map_pow] using (map_sum (Ideal.Quotient.mk w.asIdeal) _ _).symm.trans
        ((congrArg (Ideal.Quotient.mk w.asIdeal) hsum_zero).trans (map_zero _))
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    exact hSℓ (heightOneSpectrumUnderSInteger F S v) (heightOneSpectrumUnderSInteger_notMem F S v)
      (by rw [heightOneSpectrumUnderSInteger_asIdeal, Ideal.mem_comap, ← hw, Ideal.mem_comap,
            map_natCast, map_natCast]
          exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hs))
  have hpow : ζbar ^ (ℓ ^ N) = 1 :=
    (map_pow _ _ _).symm.trans (congrArg (Ideal.Quotient.mk w.asIdeal) (Subtype.ext hζ.pow_eq_one))
  have hord : orderOf ζbar = ℓ ^ N := by
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hℓ.out).mp (orderOf_dvd_of_pow_eq_one hpow)
    by_cases hlt : j < N
    · exact (hξbar_ne (orderOf_dvd_iff_pow_eq_one.mp (hjeq ▸ pow_dvd_pow ℓ (by omega)))).elim
    · rw [hjeq, show j = N by omega]
  let u : (RL ⧸ w.asIdeal)ˣ := Units.mk0 ζbar fun h0 ↦
    zero_ne_one (by rwa [h0, zero_pow (pow_ne_zero N hℓ.out.ne_zero)] at hpow)
  have hdvd := ((orderOf_units (y := u)).symm.trans hord) ▸ orderOf_dvd_card (x := u)
  rwa [Fintype.card_units, ← Nat.card_eq_fintype_card] at hdvd
private theorem etale_specAlgebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] : Etale (specHom (algebraMap R S)) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
private abbrev affChart (A T : Type u) [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Etale A T] : (specScheme A).Etale :=
  MorphismProperty.Over.mk _ (specHom (algebraMap A T)) etale_specAlgebraMap
private abbrev affHom {A T₁ T₂ : Type u} [CommRing A] [CommRing T₁] [Algebra A T₁]
    [Algebra.Etale A T₁] [CommRing T₂] [Algebra A T₂] [Algebra.Etale A T₂] (ψ : T₁ →+* T₂)
    (hψ : ∀ a, ψ (algebraMap A T₁ a) = algebraMap A T₂ a) : affChart A T₂ ⟶ affChart A T₁ :=
  MorphismProperty.Over.homMk (specHom ψ) ((specHom_comp _ _).trans (specHom_eq hψ))
private def ConstImageSieve {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Etale A T] {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra T (C j)] [∀ j, Algebra.Etale T (C j)] (X : AddCommGrpCat.{u})
    (s : ((constantSheaf (specScheme A).smallEtaleTopology AddCommGrpCat.{u}).obj X).obj.obj
      (op (affChart A T))) : Prop :=
  ∀ j : Fin r,
    let _ : Algebra A (C j) := ((algebraMap T (C j)).comp (algebraMap A T)).toAlgebra
    have : IsScalarTower A T (C j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale A (C j) := Algebra.Etale.comp A T (C j)
    (Presheaf.imageSieve (CategoryTheory.toSheafify (specScheme A).smallEtaleTopology
      ((Functor.const _).obj X)) s).arrows
        ((affHom (A := A) (algebraMap T (C j)) fun _ ↦ rfl) ≫ eqToHom rfl)
private theorem tensorMap_algebraMap {k A M M' : Type u} [Field k] [CommRing A] [Algebra k A]
    [Field M] [Algebra k M] [Field M'] [Algebra k M'] (ι : M →ₐ[k] M') (a : A) :
    tensorMapRingHom (AlgHom.id k A) ι (algebraMap A (A ⊗[k] M) a) =
      algebraMap A (A ⊗[k] M') a := by
  change (AlgHom.id k A a) ⊗ₜ[k] (ι 1) = a ⊗ₜ[k] 1; rw [AlgHom.id_apply, map_one]
private def awayLift {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] (ψ : T₁ →+* T₂)
    (x : T₁) (y : T₂) (h : ψ x = y) : Localization.Away x →+* Localization.Away y :=
  IsLocalization.Away.lift x (show IsUnit (((algebraMap T₂ (Localization.Away y)).comp ψ) x) by
    rw [RingHom.comp_apply, h]; exact IsLocalization.Away.algebraMap_isUnit y)
private theorem awayLift_apply {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] (ψ : T₁ →+* T₂)
    (x : T₁) (y : T₂) (h : ψ x = y) (z : T₁) :
    awayLift ψ x y h (algebraMap T₁ (Localization.Away x) z) =
      algebraMap T₂ (Localization.Away y) (ψ z) := IsLocalization.Away.lift_eq _ _ z
private def awayLiftHom {A T : Type u} [CommRing A] [CommRing T] [Algebra A T] [Algebra.Etale A T]
    (ψ : T →+* T) (hψ : ∀ a, ψ (algebraMap A T a) = algebraMap A T a) (x y : T) (h : ψ x = y) :
    affChart A (Localization.Away y) ⟶ affChart A (Localization.Away x) :=
  affHom (awayLift ψ x y h) fun a ↦ by
    change awayLift ψ x y h (algebraMap T _ (algebraMap A T a)) = _
    rw [awayLift_apply, hψ]; exact (IsScalarTower.algebraMap_apply A T (Localization.Away y) a).symm
private theorem awayLiftHom_fac {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Etale A T] (ψ : T →+* T) (hψ : ∀ a, ψ (algebraMap A T a) = algebraMap A T a)
    (x y : T) (h : ψ x = y) :
    awayLiftHom (A := A) ψ hψ x y h ≫
      affHom (A := A) (algebraMap T (Localization.Away x)) (fun _ ↦ rfl) =
      affHom (A := A) (algebraMap T (Localization.Away y)) (fun _ ↦ rfl) ≫
        affHom (A := A) ψ hψ :=
  MorphismProperty.Over.Hom.ext ((specHom_comp _ _).trans
    ((specHom_eq fun z ↦ awayLift_apply ψ x y h z).trans (specHom_comp _ _).symm))
private def awayMulLift {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] (ψ : T₁ →+* T₂)
    (x : T₁) (y : T₂) (h : ψ x * y = y) : Localization.Away x →+* Localization.Away y :=
  IsLocalization.Away.lift x (show IsUnit (((algebraMap T₂ (Localization.Away y)).comp ψ) x) by
    have h1 := congrArg (algebraMap T₂ (Localization.Away y)) h; rw [map_mul] at h1
    rw [RingHom.comp_apply, (IsLocalization.Away.algebraMap_isUnit y).mul_left_inj.mp
      (h1.trans (one_mul _).symm)]; exact isUnit_one)
private theorem awayMulLift_apply {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂] (ψ : T₁ →+* T₂)
    (x : T₁) (y : T₂) (h : ψ x * y = y) (z : T₁) :
    awayMulLift ψ x y h (algebraMap T₁ (Localization.Away x) z) =
      algebraMap T₂ (Localization.Away y) (ψ z) := IsLocalization.Away.lift_eq _ _ z
private theorem exists_pi_single_eq_one {k B W : Type u} [Field k] [CommRing B] [Algebra k B]
    [Finite W] [DecidableEq W] (K : W → Type u) [∀ u, Field (K u)] [∀ u, Algebra k (K u)]
    (ePi : B ≃ₐ[k] ∀ u : W, K u) (τ : B →ₐ[k] SeparableClosure k) :
    ∃ w : W, τ (ePi.symm (Pi.single w 1)) = 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  have hsum1 : ∑ w : W, τ (ePi.symm (Pi.single w 1)) = 1 := by
    rw [← map_sum, ← map_sum, show (∑ w : W, Pi.single w (1 : K w)) = 1 by
      funext u; simp [Finset.sum_apply], map_one, map_one]
  by_contra hall; push Not at hall
  have h0 (w : W) : τ (ePi.symm (Pi.single w 1)) = 0 := by
    let x := τ (ePi.symm (Pi.single w 1))
    have hidem : x * x = x := by
      dsimp only [x]; rw [← map_mul, ← map_mul]; congr 2; funext u
      by_cases h : u = w; · { subst h; simp }; · simp [h]
    exact (mul_eq_zero.mp (show x * (x - 1) = 0 by
      rw [mul_sub, mul_one, hidem, sub_self])).resolve_right (sub_ne_zero.mpr (hall w))
  simp [h0] at hsum1
private theorem mk_map_eq_one_of_comap {R R' : Type u} [CommRing R] [CommRing R']
    (inc : R →+* R') (I : Ideal R) (I' : Ideal R') (h : I = I'.comap inc) (y : R)
    (hy : Ideal.Quotient.mk I y = 1) : Ideal.Quotient.mk I' (inc y) = 1 := by
  have h1 : y - 1 ∈ I := Ideal.Quotient.eq.mp (hy.trans (map_one (Ideal.Quotient.mk I)).symm)
  exact (Ideal.Quotient.eq.mpr (by
    rw [← map_one inc, ← map_sub inc]; exact Ideal.mem_comap.mp (h ▸ h1))).trans
      (map_one (Ideal.Quotient.mk I'))
private theorem apply_eq_one_of_pi_eval_eq_one {k B W : Type u} [Field k] [CommRing B]
    [Algebra k B] [DecidableEq W] (K : W → Type u) [∀ u, Field (K u)] [∀ u, Algebra k (K u)]
    (ePi : B ≃ₐ[k] ∀ u : W, K u) (τ : B →ₐ[k] SeparableClosure k) (w : W)
    (hw : τ (ePi.symm (Pi.single w 1)) = 1) (x : B) (hx : ePi x w = 1) : τ x = 1 := by
  have h1 := congrArg (fun z ↦ τ (ePi.symm z)) (show ePi x * Pi.single w 1 = Pi.single w 1 by
    funext u; by_cases h : u = w; · { rw [h]; simp [hx] }; · simp [h])
  rw [map_mul, map_mul, ePi.symm_apply_apply, hw, mul_one] at h1; exact h1
private def FrobClopenProp {k A B M₁ α : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M₁] [Algebra k M₁] [DecidableEq α] (fBA : B →ₐ[k] A)
    (σM₁ : M₁ →ₐ[k] M₁) (φL : α → α) (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) : Prop :=
  ∀ τ : α,
    Algebra.TensorProduct.map (AlgHom.id k A) σM₁
      (Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single (φL τ) 1))) =
    Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single τ 1))
private def MulClopenProp {k A B B' M₁ M' α α' : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [Field M₁] [Algebra k M₁]
    [Field M'] [Algebra k M'] [DecidableEq α] [DecidableEq α'] (fBA : B →ₐ[k] A)
    (fB'A : B' →ₐ[k] A) (ι : M₁ →ₐ[k] M') (res : α' → α)
    (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) (eB' : B' ⊗[k] M' ≃+* (α' → M')) : Prop :=
  ∀ τ' : α',
    Algebra.TensorProduct.map (AlgHom.id k A) ι
        (Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single (res τ') 1))) *
      Algebra.TensorProduct.map fB'A (AlgHom.id k M') (eB'.symm (Pi.single τ' 1)) =
    Algebra.TensorProduct.map fB'A (AlgHom.id k M') (eB'.symm (Pi.single τ' 1))
private theorem mul_clopenIdempotent_eq {k A B B' M₁ M' : Type u} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [Field M₁] [Algebra k M₁]
    [Field M'] [Algebra k M'] (fBA : B →ₐ[k] A) (fB'A : B' →ₐ[k] A) (incBB' : B →ₐ[k] B')
    (hcomm : fB'A.comp incBB' = fBA) (ι : M₁ →ₐ[k] M') (j₁ : M₁ →+* SeparableClosure k)
    (j' : M' →+* SeparableClosure k) (hj'_inj : Function.Injective j') (hj : ∀ m, j' (ι m) = j₁ m)
    [DecidableEq (B →ₐ[k] SeparableClosure k)] [DecidableEq (B' →ₐ[k] SeparableClosure k)]
    (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁))
    (heB₁ : ∀ (b : B) (m : M₁) (τ : B →ₐ[k] SeparableClosure k),
      j₁ (eB₁ (b ⊗ₜ m) τ) = τ b * j₁ m)
    (eB' : B' ⊗[k] M' ≃+* ((B' →ₐ[k] SeparableClosure k) → M'))
    (heB' : ∀ (b : B') (m : M') (τ' : B' →ₐ[k] SeparableClosure k),
      j' (eB' (b ⊗ₜ m) τ') = τ' b * j' m) :
    MulClopenProp fBA fB'A ι (fun τ' ↦ τ'.comp incBB') eB₁ eB' := fun τ' ↦ by
  let incB : B ⊗[k] M₁ →ₐ[k] B' ⊗[k] M' := Algebra.TensorProduct.map incBB' ι
  have hB : incB (eB₁.symm (Pi.single (τ'.comp incBB') 1)) * eB'.symm (Pi.single τ' 1) =
      eB'.symm (Pi.single τ' 1) := by
    apply eB'.injective; rw [eB'.map_mul, eB'.apply_symm_apply]; funext τ''
    rw [Pi.mul_apply]; by_cases hτ : τ'' = τ'
    · rw [hτ, Pi.single_eq_same, mul_one]; apply hj'_inj
      have hval (z : B ⊗[k] M₁) : j' (eB' (incB z) τ') = j₁ (eB₁ z (τ'.comp incBB')) := by
        induction z using TensorProduct.inductionOn with
        | tmul b m => rw [Algebra.TensorProduct.map_tmul, heB' _ _ τ', heB₁ b m _, hj]; rfl
        | add _ _ hx hy => simp [map_add, hx, hy]
      rw [hval, eB₁.apply_symm_apply, Pi.single_eq_same, map_one, map_one]
    · rw [Pi.single_eq_of_ne hτ, mul_zero]
  have hcommT (z : B ⊗[k] M₁) : Algebra.TensorProduct.map fB'A (AlgHom.id k M') (incB z) =
      Algebra.TensorProduct.map (AlgHom.id k A) ι
        (Algebra.TensorProduct.map fBA (AlgHom.id k M₁) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b m => simp [incB, Algebra.TensorProduct.map_tmul, ← AlgHom.comp_apply, hcomm]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have h1 := congrArg (Algebra.TensorProduct.map fB'A (AlgHom.id k M')) hB
  rwa [map_mul, hcommT] at h1

private theorem constSheaf_clopen_eq {A T T₁ : Type u} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Etale A T] [CommRing T₁] [Algebra A T₁] [Algebra.Etale A T₁] (ψ : T →+* T₁)
    (hψ : ∀ a, ψ (algebraMap A T a) = algebraMap A T₁ a) (e₁ : T₁) {r : ℕ} (C : Fin r → Type u)
    [∀ j, CommRing (C j)] [∀ j, Algebra T (C j)] [∀ j, Algebra.Etale T (C j)]
    (hLift : ∃ (j : Fin r) (φ : C j →+* Localization.Away e₁),
      ∀ z : T, φ (algebraMap T (C j) z) = algebraMap T₁ (Localization.Away e₁) (ψ z))
    (X : AddCommGrpCat.{u}) :
    let G := (constantSheaf (specScheme A).smallEtaleTopology AddCommGrpCat.{u}).obj X
    let fU₁ : affChart A (Localization.Away e₁) ⟶ affChart A T₁ :=
      affHom (algebraMap T₁ (Localization.Away e₁)) fun _ ↦ rfl
    let mT₁ : affChart A T₁ ⟶ affChart A T := affHom ψ hψ
    ∀ (s : G.obj.obj (op (affChart A T))) (hCS : ConstImageSieve C X s),
      (G.obj.map (fU₁ ≫ mT₁).op).hom s =
        constSheafSec A X (affChart A (Localization.Away e₁))
          (Classical.choose (hCS (Classical.choose hLift))) := by
  intro G fU₁ mT₁ s hCS
  let j := Classical.choose hLift; let φj := Classical.choose (Classical.choose_spec hLift)
  have hφj := Classical.choose_spec (Classical.choose_spec hLift)
  let _ : Algebra A (C j) := ((algebraMap T (C j)).comp (algebraMap A T)).toAlgebra
  have : IsScalarTower A T (C j) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale A (C j) := Algebra.Etale.comp A T (C j)
  let gτ : affChart A (Localization.Away e₁) ⟶ affChart A (C j) := affHom φj fun a ↦ by
    change φj (algebraMap T (C j) (algebraMap A T a)) = _
    rw [hφj, hψ]; exact (IsScalarTower.algebraMap_apply A T₁ (Localization.Away e₁) a).symm
  let gV : affChart A (C j) ⟶ affChart A T := affHom (algebraMap T (C j)) fun _ ↦ rfl
  have hfac : gτ ≫ gV = fU₁ ≫ mT₁ := MorphismProperty.Over.Hom.ext
    ((specHom_comp _ _).trans ((specHom_eq fun z ↦ hφj z).trans (specHom_comp _ _).symm))
  rw [← hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ← (Classical.choose_spec (hCS j)).trans (congrArg (fun ψ' : affChart A (C j) ⟶ affChart A T ↦
      (G.obj.map ψ'.op).hom s) (Category.comp_id gV))]
  exact constSheafSec_map X gτ (Classical.choose (hCS j))
private theorem exists_glued_frobDiff_of_clopenLift {A T T₁ T' ι₁ ι' : Type u} [CommRing A]
    [CommRing T] [Algebra A T] [Algebra.Etale A T] [CommRing T₁] [Algebra A T₁]
    [Algebra.Etale A T₁] [CommRing T'] [Algebra A T'] [Algebra.Etale A T'] [Fintype ι']
    (ψ₁ : T →+* T₁) (hψ₁ : ∀ a, ψ₁ (algebraMap A T a) = algebraMap A T₁ a)
    (ψ₁' : T₁ →+* T') (hψ₁' : ∀ a, ψ₁' (algebraMap A T₁ a) = algebraMap A T' a)
    (ψ' : T →+* T') (hψ' : ∀ a, ψ' (algebraMap A T a) = algebraMap A T' a)
    (hcomp : ∀ z : T, ψ₁' (ψ₁ z) = ψ' z)
    (φσ : T' →+* T') (hφσA : ∀ a, φσ (algebraMap A T' a) = algebraMap A T' a)
    (e₁ : ι₁ → T₁) (e' : ι' → T') (he'_orth : ∀ i j, i ≠ j → e' i * e' j = 0)
    (he'_sum : ∑ i, e' i = 1) (φ : ι' → ι') (res : ι' → ι₁)
    (hφσ_e : ∀ i, φσ (e' (φ i)) = e' i) (hmul_e : ∀ i, ψ₁' (e₁ (res i)) * e' i = e' i)
    {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra T (C j)]
    [∀ j, Algebra.Etale T (C j)]
    (hLift : ∀ i : ι₁, ∃ (j : Fin r) (φj : C j →+* Localization.Away (e₁ i)),
      ∀ z : T, φj (algebraMap T (C j) z) = algebraMap T₁ (Localization.Away (e₁ i)) (ψ₁ z))
    (X : AddCommGrpCat.{u}) :
    let G := (constantSheaf (specScheme A).smallEtaleTopology AddCommGrpCat.{u}).obj X
    ∀ (s : G.obj.obj (op (affChart A T))) (hCS : ConstImageSieve C X s) (h : ι' → X),
      (∀ i : ι', h (φ i) - h i = Classical.choose (hCS (Classical.choose (hLift (res i))))) →
      ∃ t : G.obj.obj (op (affChart A T')),
        (G.obj.map (affHom φσ hφσA).op).hom t - t = (G.obj.map (affHom ψ' hψ').op).hom s := by
  intro G s hCS h hh
  let mT₁ : affChart A T₁ ⟶ affChart A T := affHom ψ₁ hψ₁
  let fU₁ (j : ι₁) : affChart A (Localization.Away (e₁ j)) ⟶ affChart A T₁ :=
    affHom (algebraMap T₁ (Localization.Away (e₁ j))) fun _ ↦ rfl
  let U' (i : ι') := affChart A (Localization.Away (e' i))
  let fU' (i : ι') : U' i ⟶ affChart A T' :=
    affHom (algebraMap T' (Localization.Away (e' i))) fun _ ↦ rfl
  have hfU'_eq (i : ι') : (fU' i).left = eqToHom (congrArg (fun Y : (specScheme A).Etale ↦ Y.left)
      rfl) ≫ specHom (algebraMap T' (Localization.Away (e' i))) ≫
      eqToHom (congrArg (fun Y : (specScheme A).Etale ↦ Y.left) rfl) := (eqToHom_comp_eq _ _ _).symm
  obtain ⟨t, ht, _⟩ := exists_unique_glued_clopen_section e' he'_orth he'_sum G (affChart A T') rfl
    U' (fun _ ↦ rfl) fU' hfU'_eq (fun i ↦ constSheafSec A X (U' i) (h i))
  refine ⟨t, ?_⟩
  obtain ⟨_, _, huniq⟩ := exists_unique_glued_clopen_section e' he'_orth he'_sum G (affChart A T')
    rfl U' (fun _ ↦ rfl) fU' hfU'_eq
    (fun i ↦ constSheafSec A X (U' i) (Classical.choose (hCS (Classical.choose (hLift (res i))))))
  refine (huniq _ fun i ↦ ?_).trans (huniq _ fun i ↦ ?_).symm
  · have hfac := awayLiftHom_fac (A := A) φσ hφσA (e' (φ i)) (e' i) (hφσ_e i)
    rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hfac,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ht (φ i), ht i,
      constSheafSec_map, constSheafSec, constSheafSec, ← map_sub, hh i]; rfl
  · let ρ₁ := awayMulLift ψ₁' (e₁ (res i)) (e' i) (hmul_e i)
    let q' : U' i ⟶ affChart A (Localization.Away (e₁ (res i))) := affHom ρ₁ fun a ↦ by
      change ρ₁ (algebraMap T₁ _ (algebraMap A T₁ a)) = _
      dsimp only [ρ₁]; rw [awayMulLift_apply, hψ₁']
      exact (IsScalarTower.algebraMap_apply A T' (Localization.Away (e' i)) a).symm
    have hfac : q' ≫ fU₁ (res i) ≫ mT₁ = fU' i ≫ affHom ψ' hψ' := MorphismProperty.Over.Hom.ext <|
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((specHom_comp _ _).trans
        (specHom_eq (g := (algebraMap T' (Localization.Away (e' i))).comp ψ₁')
          fun z ↦ awayMulLift_apply ψ₁' _ _ (hmul_e i) z))).trans
        ((specHom_comp _ _).trans ((specHom_eq fun z ↦ by
          change algebraMap T' (Localization.Away (e' i)) (ψ₁' (ψ₁ z)) = _; rw [hcomp z]; rfl).trans
          (specHom_comp _ _).symm)))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hfac, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply,
      constSheaf_clopen_eq ψ₁ hψ₁ (e₁ (res i)) C (hLift (res i)) X s hCS, constSheafSec_map]
private theorem exists_frobDiff_constInt_of_clopenLift {A T T₁ ι : Type u} [CommRing A]
    [CommRing T] [Algebra A T] [Algebra.Etale A T] [CommRing T₁] [Algebra A T₁]
    [Algebra.Etale A T₁] [Fintype ι] (φL : Equiv.Perm ι) (ψ₁ : T →+* T₁)
    (hψ₁ : ∀ a, ψ₁ (algebraMap A T a) = algebraMap A T₁ a) (φσ₁ : T₁ →+* T₁)
    (hφσ₁A : ∀ a, φσ₁ (algebraMap A T₁ a) = algebraMap A T₁ a) (e₁ : ι → T₁)
    (he₁_orth : ∀ i j, i ≠ j → e₁ i * e₁ j = 0) (he₁_sum : ∑ i, e₁ i = 1)
    (hφσ₁_e : ∀ τ, φσ₁ (e₁ (φL τ)) = e₁ τ) (hidem₁ : ∀ τ, e₁ τ * e₁ τ = e₁ τ)
    (hne_e₁ : ∀ τ, e₁ τ ≠ 0) {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)]
    [∀ j, Algebra T (C j)] [∀ j, Algebra.Etale T (C j)]
    (hLift : ∀ τ : ι, ∃ (j : Fin r) (φj : C j →+* Localization.Away (e₁ τ)),
      ∀ z : T, φj (algebraMap T (C j) z) = algebraMap T₁ (Localization.Away (e₁ τ)) (ψ₁ z)) :
    let X := AddCommGrpCat.of (ULift.{u} ℤ); let G := constInt A
    let mT₁ : affChart A T₁ ⟶ affChart A T := affHom ψ₁ hψ₁
    let mFrobT₁ : affChart A T₁ ⟶ affChart A T₁ := affHom φσ₁ hφσ₁A
    ∀ (s : G.obj.obj (op (affChart A T))), ConstImageSieve C X s →
      ∀ (r_tot : ℕ), 0 < r_tot → (∀ τ : ι, Function.minimalPeriod φL τ ∣ r_tot) →
      (∑ i ∈ Finset.range r_tot, ((G.obj.map mFrobT₁.op).hom^[i]) ((G.obj.map mT₁.op).hom s)) = 0 →
      ∃ t : G.obj.obj (op (affChart A T₁)),
        (G.obj.map mFrobT₁.op).hom t - t = (G.obj.map mT₁.op).hom s := by
  intro X G mT₁ mFrobT₁ s hCS r_tot hr_pos hd_dvd hS_zero
  let c₀ (τ' : ι) : ℤ := (Classical.choose (hCS (Classical.choose (hLift τ')))).down
  have horb_zero (τ : ι) : ∑ i ∈ Finset.range (Function.minimalPeriod φL τ), c₀ (φL^[i] τ) = 0 := by
    let U₁ (τ' : ι) := affChart A (Localization.Away (e₁ τ'))
    let fU₁ (τ' : ι) : U₁ τ' ⟶ affChart A T₁ :=
      affHom (algebraMap T₁ (Localization.Away (e₁ τ'))) fun _ ↦ rfl
    have hact_s₁ (i : ℕ) (τ' : ι) : (G.obj.map (fU₁ τ').op).hom
        (((G.obj.map mFrobT₁.op).hom^[i]) ((G.obj.map mT₁.op).hom s)) =
          constSheafSec A X (U₁ τ') ⟨c₀ (φL^[i] τ')⟩ := by
      induction i generalizing τ' with
      | zero =>
        rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        exact constSheaf_clopen_eq ψ₁ hψ₁ (e₁ τ') C (hLift τ') X s hCS
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfac := awayLiftHom_fac (A := A) φσ₁ hφσ₁A (e₁ (φL τ')) (e₁ τ') (hφσ₁_e τ')
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← hfac, op_comp,
          Functor.map_comp, ConcreteCategory.comp_apply, ih (φL τ'), constSheafSec_map]
        exact congrArg (fun u ↦ constSheafSec A X (U₁ τ') ⟨c₀ u⟩)
          ((Function.iterate_succ_apply φL i τ').symm.trans (Function.iterate_succ_apply' φL i τ'))
    have hsum_zero : constSheafSec A X (U₁ τ) ⟨∑ i ∈ Finset.range r_tot, c₀ (φL^[i] τ)⟩ = 0 := by
      have h1 := congrArg (G.obj.map (fU₁ τ).op).hom hS_zero; rw [map_zero, map_sum] at h1
      have h3 : ∀ m, (∑ i ∈ Finset.range m, (⟨c₀ (φL^[i] τ)⟩ : ULift.{u} ℤ)) =
          ⟨∑ i ∈ Finset.range m, c₀ (φL^[i] τ)⟩ := fun m ↦ by
        induction m with | zero => rfl | succ n ih => simp [Finset.sum_range_succ, ih]; rfl
      rw [← h3 r_tot, constSheafSec, map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ (hact_s₁ i τ).symm).trans h1
    have hnt : Nontrivial (Localization.Away (e₁ τ)) := ⟨⟨0, 1, fun h01 ↦ by
      rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers (e₁ τ)) (Localization.Away (e₁ τ))
        1).mp (by rw [map_one]; exact h01.symm) with ⟨⟨x, n, hx⟩, hn⟩
      have hn' : e₁ τ ^ n = 0 := hx.trans ((mul_one x).symm.trans hn)
      cases n with
      | zero => exact hne_e₁ τ (by simpa [pow_zero] using congrArg (e₁ τ * ·) hn')
      | succ n =>
        have hpow : ∀ m, e₁ τ ^ (m + 1) = e₁ τ := fun m ↦ by
          induction m with | zero => simp | succ m ih => rw [pow_succ, ih, hidem₁ τ]
        exact hne_e₁ τ ((hpow n).symm.trans hn')⟩⟩
    obtain ⟨𝔪, _⟩ := Ideal.exists_maximal (Localization.Away (e₁ τ))
    have hrtot_eq := congrArg ULift.down
      (eq_zero_of_constSheafSec_eq_zero X (U₁ τ) ⟨⟨𝔪, inferInstance⟩⟩ _ hsum_zero)
    obtain ⟨q, hq⟩ := hd_dvd τ
    have hq_ne : (q : ℤ) ≠ 0 := fun h0 ↦ by rw [Int.ofNat_eq_zero.mp h0, mul_zero] at hq; omega
    rw [hq, mul_comm, orbit_sum_mul_minimalPeriod φL c₀ τ q] at hrtot_eq
    exact (mul_eq_zero.mp hrtot_eq).resolve_left hq_ne
  obtain ⟨h, hh⟩ := exists_coboundary_of_orbit_sum_zero φL c₀ horb_zero
  exact exists_glued_frobDiff_of_clopenLift ψ₁ hψ₁ (RingHom.id _) (fun _ ↦ rfl) ψ₁ hψ₁
    (fun _ ↦ rfl) φσ₁ hφσ₁A e₁ e₁ he₁_orth he₁_sum φL id hφσ₁_e hidem₁ C hLift X s hCS
    (fun τ ↦ ⟨h τ⟩) (fun τ ↦ ULift.ext (hh τ))
private theorem exists_card_eq_pow_of_comap {R R' : Type u} [CommRing R] [CommRing R']
    (inc : R →+* R') (I : Ideal R) (I' : Ideal R') [I.IsMaximal] [I'.IsMaximal]
    [Finite (R ⧸ I)] [Finite (R' ⧸ I')] (hle : I ≤ I'.comap inc) :
    ∃ e : ℕ, 1 ≤ e ∧ Nat.card (R' ⧸ I') = Nat.card (R ⧸ I) ^ e := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  let _ : Field (R' ⧸ I') := Ideal.Quotient.field I'
  let _ : Algebra (R ⧸ I) (R' ⧸ I') := (Ideal.Quotient.lift I ((Ideal.Quotient.mk I').comp inc)
    (fun _ hu ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp (hle hu)))).toAlgebra
  have : Module.Finite (R ⧸ I) (R' ⧸ I') := Module.Finite.of_finite
  let _ : Fintype (R ⧸ I) := Fintype.ofFinite _; let _ : Fintype (R' ⧸ I') := Fintype.ofFinite _
  exact ⟨Module.finrank (R ⧸ I) (R' ⧸ I'), Module.finrank_pos, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank⟩
private theorem orbit_sum_zero_of_card_tower {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {α α' : Type*} (φL : Equiv.Perm α) (φ' : Equiv.Perm α') (res : α' → α)
    (hres : ∀ τ', res (φ' τ') = φL (res τ')) {q a a₀ a' e₁ e₂ m N Kmax : ℕ}
    (hq : 2 ≤ q) (ha₀ : 2 ≤ a₀) (he₂ : 1 ≤ e₂) (hN : m + Kmax + 1 ≤ N)
    (hdiv0 : ℓ ∣ a₀ - 1) (hKmax : multiplicity ℓ (a₀ - 1) ≤ Kmax) (hdivN : ℓ ^ N ∣ a' - 1)
    (c₀ : α → ZMod (ℓ ^ m)) (τ' : α') (hcardL : a = q ^ Function.minimalPeriod φL (res τ'))
    (hcard0 : a₀ = a ^ e₁) (hcard'0 : a' = a₀ ^ e₂)
    (hcard' : a' = q ^ Function.minimalPeriod φ' τ') :
    ∑ i ∈ Finset.range (Function.minimalPeriod φ' τ'), c₀ (res (φ'^[i] τ')) = 0 := by
  have hres_iter (i : ℕ) : res (φ'^[i] τ') = φL^[i] (res τ') := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hres, ih]
  have hmul_deg : Function.minimalPeriod φ' τ' = (e₁ * e₂) * Function.minimalPeriod φL (res τ') :=
    Nat.pow_right_injective hq (by
      dsimp only; rw [← hcard', hcard'0, hcard0, hcardL, ← pow_mul, ← pow_mul]; congr 1; ring)
  have hdiv_q : ℓ ^ m ∣ e₁ * e₂ := dvd_mul_of_dvd_right (pow_dvd_of_pow_dvd_pow_sub_one hℓ2 ha₀ he₂
    hdiv0 (by omega) (hcard'0 ▸ hdivN)) e₁
  rw [hmul_deg, Finset.sum_congr rfl fun i _ ↦ congrArg c₀ (hres_iter i),
    orbit_sum_mul_minimalPeriod φL c₀ (res τ') (e₁ * e₂),
    (ZMod.natCast_eq_zero_iff (e₁ * e₂) (ℓ ^ m)).mpr hdiv_q, zero_mul]
private abbrev LayerPlaces (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) : Type u :=
  let _ : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
  { w : HeightOneSpectrum (layerSInt F S L) //
    w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal }
private theorem layer_card_eq_pow_minimalPeriod (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L : UnramifiedSepLayer F S) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    have : Finite k := finite_residueField_sInteger F S v
    let _ : DecidableEq (LayerPlaces S v L) := Classical.decEq _
    let _ (u : LayerPlaces S v L) : Algebra k (layerSInt F S L ⧸ u.1.asIdeal) :=
      (layerQuotHom F S v L u).toAlgebra
    ∀ [Finite (layerFiberRing F S v L →ₐ[k] SeparableClosure k)]
      (τ : layerFiberRing F S v L →ₐ[k] SeparableClosure k) (w : LayerPlaces S v L),
      τ ((layerFiberEquivPi F S v L).symm (Pi.single w 1)) = 1 →
      Nat.card (layerSInt F S L ⧸ w.1.asIdeal) =
        Nat.card k ^ Function.minimalPeriod (frobInvPerm (k := k)) τ := by
  intro k _ _ _ _ hfinHom τ w hw
  have : NumberField L.field := instNumberFieldUnramifiedSepLayer L
  have : Finite (LayerPlaces S v L) := finite_primesOverSInteger F S v L
  let _ (u : LayerPlaces S v L) : Field (layerSInt F S L ⧸ u.1.asIdeal) :=
    Ideal.Quotient.field u.1.asIdeal
  have (u : LayerPlaces S v L) : Finite (layerSInt F S L ⧸ u.1.asIdeal) :=
    finite_residueField_sInteger L.field (primesAbovePullback (E := L.field) S) u.1
  exact minimalPeriod_frobInv_eq_finrank (fun u : LayerPlaces S v L ↦ layerSInt F S L ⧸ u.1.asIdeal)
    (layerFiberEquivPi F S v L) hfinHom τ w hw
private theorem exists_finite_bound {α : Type*} [Finite α] (g : α → ℕ) :
    ∃ K : ℕ, ∀ a : α, g a ≤ K := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ⟨Finset.univ.sup g, fun a ↦ Finset.le_sup (f := g) (Finset.mem_univ a)⟩
private theorem exists_tower_places_eval_one (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (L L₀ L' : UnramifiedSepLayer F S)
    (hLL₀ : L.field ≤ L₀.field) (hL₀L' : L₀.field ≤ L'.field) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    let _ : NumberField L.field := instNumberFieldUnramifiedSepLayer L
    let _ : NumberField L₀.field := instNumberFieldUnramifiedSepLayer L₀
    let _ : NumberField L'.field := instNumberFieldUnramifiedSepLayer L'
    let _ : Algebra (S.integer F) (layerSInt F S L) := instAlgebraSIntegerLayerSInt F S L
    let _ : Algebra (S.integer F) (layerSInt F S L₀) := instAlgebraSIntegerLayerSInt F S L₀
    let _ : Algebra (S.integer F) (layerSInt F S L') := instAlgebraSIntegerLayerSInt F S L'
    let WL := { w : HeightOneSpectrum (layerSInt F S L) //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal }
    let W₀ := { w : HeightOneSpectrum (layerSInt F S L₀) //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L₀)) = v.asIdeal }
    let W' := { w : HeightOneSpectrum (layerSInt F S L') //
      w.asIdeal.comap (algebraMap (S.integer F) (layerSInt F S L')) = v.asIdeal }
    let _ (u : W') : Algebra k (layerSInt F S L' ⧸ u.1.asIdeal) :=
      (layerQuotHom F S v L' u).toAlgebra
    let _ (u : WL) : Algebra k (layerSInt F S L ⧸ u.1.asIdeal) := (layerQuotHom F S v L u).toAlgebra
    let _ : DecidableEq W' := Classical.decEq _; let _ : DecidableEq WL := Classical.decEq _
    ∀ τ' : layerFiberRing F S v L' →ₐ[k] SeparableClosure k,
      ∃ (w' : W') (w₀ : W₀) (w : WL),
        w₀.1.asIdeal = w'.1.asIdeal.comap (layerSIntInc S hL₀L') ∧
        w.1.asIdeal = w₀.1.asIdeal.comap (layerSIntInc S hLL₀) ∧
        τ' ((layerFiberEquivPi F S v L').symm (Pi.single w' 1)) = 1 ∧
        (τ'.comp (layerFiberInc (F := F) S v (hLL₀.trans hL₀L')))
          ((layerFiberEquivPi F S v L).symm (Pi.single w 1)) = 1 := by
  intro k _ _ _ _ _ _ _ WL W₀ W' _ _ _ _ τ'
  have : Finite W' := finite_primesOverSInteger F S v L'
  let _ (u : W') : Field (layerSInt F S L' ⧸ u.1.asIdeal) := Ideal.Quotient.field u.1.asIdeal
  let ePi' := layerFiberEquivPi F S v L'; let ePiL := layerFiberEquivPi F S v L
  obtain ⟨w', hw'⟩ := exists_pi_single_eq_one (fun u : W' ↦ layerSInt F S L' ⧸ u.1.asIdeal) ePi' τ'
  let w₀I : Ideal (layerSInt F S L₀) := w'.1.asIdeal.comap (layerSIntInc S hL₀L')
  have hw₀_comap : w₀I.comap (algebraMap (S.integer F) (layerSInt F S L₀)) = v.asIdeal :=
    (Ideal.comap_comap _ _).trans ((show (layerSIntInc S hL₀L').comp
      (algebraMap (S.integer F) (layerSInt F S L₀)) =
      algebraMap (S.integer F) (layerSInt F S L') from RingHom.ext fun _ ↦ rfl).symm ▸ w'.2)
  have hw₀_ne : w₀I ≠ ⊥ := fun hbot ↦ v.ne_bot <| hw₀_comap.symm.trans <| by
    rw [hbot, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp fun a b hab ↦
      Subtype.ext ((algebraMap F L₀.field).injective (congrArg Subtype.val hab))
  let w₀ : W₀ := ⟨⟨w₀I, Ideal.IsPrime.comap _, hw₀_ne⟩, hw₀_comap⟩
  let wI : Ideal (layerSInt F S L) := w₀.1.asIdeal.comap (layerSIntInc S hLL₀)
  have hw_comap : wI.comap (algebraMap (S.integer F) (layerSInt F S L)) = v.asIdeal :=
    (Ideal.comap_comap _ _).trans ((show (layerSIntInc S hLL₀).comp
      (algebraMap (S.integer F) (layerSInt F S L)) =
      algebraMap (S.integer F) (layerSInt F S L₀) from RingHom.ext fun _ ↦ rfl).symm ▸ w₀.2)
  have hw_ne : wI ≠ ⊥ := fun hbot ↦ v.ne_bot <| hw_comap.symm.trans <| by
    rw [hbot, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp fun a b hab ↦
      Subtype.ext ((algebraMap F L.field).injective (congrArg Subtype.val hab))
  let w : WL := ⟨⟨wI, Ideal.IsPrime.comap _, hw_ne⟩, hw_comap⟩
  have hLL' : L.field ≤ L'.field := hLL₀.trans hL₀L'
  refine ⟨w', w₀, w, rfl, rfl, hw', ?_⟩; let b := ePiL.symm (Pi.single w 1)
  have hcomp_w' : ePi' (layerFiberInc (F := F) S v hLL' b) w' = 1 := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
    have hyw : Ideal.Quotient.mk w.1.asIdeal y = 1 :=
      (show ePiL (Ideal.Quotient.mk (layerFiberIdeal F S v L) y) w =
        Ideal.Quotient.mk w.1.asIdeal y from rfl).symm.trans ((congrArg (fun z ↦ ePiL z w)
        hy).trans ((congrFun (ePiL.apply_symm_apply (Pi.single w 1)) w).trans
          (Pi.single_eq_same w 1)))
    have hinc_w' : Ideal.Quotient.mk w'.1.asIdeal (layerSIntInc S hLL' y) = 1 :=
      mk_map_eq_one_of_comap (layerSIntInc S hLL') w.1.asIdeal w'.1.asIdeal
        (Ideal.ext fun z ↦ by
          change layerSIntInc S hL₀L' (layerSIntInc S hLL₀ z) ∈ w'.1.asIdeal ↔
            layerSIntInc S hLL' z ∈ w'.1.asIdeal
          rw [show layerSIntInc S hL₀L' (layerSIntInc S hLL₀ z) = layerSIntInc S hLL' z from
            Subtype.ext rfl]) y hyw
    exact (congrArg (fun z ↦ ePi' z w') ((congrArg (layerFiberInc (F := F) S v hLL')
      hy.symm).trans (layerFiberInc_mk (F := F) S v hLL' y (layerSIntInc S hLL' y) rfl))).trans
      hinc_w'
  exact apply_eq_one_of_pi_eval_eq_one (fun u : W' ↦ layerSInt F S L' ⧸ u.1.asIdeal) ePi'
    τ' w' hw' (layerFiberInc (F := F) S v hLL' b) hcomp_w'
private theorem orbit_sum_zero_of_tower {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : HeightOneSpectrum (S.integer F))
    (m N Kmax : ℕ) (hN : m + Kmax + 1 ≤ N) (L L₀ L' : UnramifiedSepLayer F S)
    (hLL₀ : L.field ≤ L₀.field) (hL₀L' : L₀.field ≤ L'.field) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    have : Finite k := finite_residueField_sInteger F S v
    ∀ [Finite (layerFiberRing F S v L →ₐ[k] SeparableClosure k)]
      [Finite (layerFiberRing F S v L' →ₐ[k] SeparableClosure k)]
      (_ : ∀ w₀ : LayerPlaces S v L₀, ℓ ∣ Nat.card (layerSInt F S L₀ ⧸ w₀.1.asIdeal) - 1)
      (_ : ∀ w₀ : LayerPlaces S v L₀,
        multiplicity ℓ (Nat.card (layerSInt F S L₀ ⧸ w₀.1.asIdeal) - 1) ≤ Kmax)
      (_ : ∀ w' : LayerPlaces S v L', ℓ ^ N ∣ Nat.card (layerSInt F S L' ⧸ w'.1.asIdeal) - 1)
      (c₀ : (layerFiberRing F S v L →ₐ[k] SeparableClosure k) → ZMod (ℓ ^ m))
      (τ' : layerFiberRing F S v L' →ₐ[k] SeparableClosure k),
      ∑ i ∈ Finset.range (Function.minimalPeriod (frobInvPerm (k := k)) τ'),
        c₀ (((frobInvPerm (k := k))^[i] τ').comp (layerFiberInc (F := F) S v (hLL₀.trans hL₀L'))) =
        0 := by
  intro k _ _ hfinHom₁ hfinHom' hdiv0_all hKmax_all hdivN_all c₀ τ'
  have := instNumberFieldUnramifiedSepLayer L; have := instNumberFieldUnramifiedSepLayer L₀
  have := instNumberFieldUnramifiedSepLayer L'
  obtain ⟨w', w₀, w, hw₀eq, hweq, hw', hres_w⟩ :=
    exists_tower_places_eval_one S v L L₀ L' hLL₀ hL₀L' τ'
  have := finite_residueField_sInteger L'.field (primesAbovePullback (E := L'.field) S) w'.1
  have := finite_residueField_sInteger L.field (primesAbovePullback (E := L.field) S) w.1
  have := finite_residueField_sInteger L₀.field (primesAbovePullback (E := L₀.field) S) w₀.1
  have ha₀ : 2 ≤ Nat.card (layerSInt F S L₀ ⧸ w₀.1.asIdeal) :=
    let _ : Field (layerSInt F S L₀ ⧸ w₀.1.asIdeal) := Ideal.Quotient.field w₀.1.asIdeal
    Finite.one_lt_card
  obtain ⟨e₁, _, hcard0⟩ := exists_card_eq_pow_of_comap (layerSIntInc S hLL₀) _ _ hweq.le
  obtain ⟨e₂, he₂, hcard'0⟩ := exists_card_eq_pow_of_comap (layerSIntInc S hL₀L') _ _ hw₀eq.le
  exact orbit_sum_zero_of_card_tower hℓ2 (frobInvPerm (k := k)) (frobInvPerm (k := k))
    (fun τ' ↦ τ'.comp (layerFiberInc (F := F) S v (hLL₀.trans hL₀L')))
    (fun _ ↦ rfl) Finite.one_lt_card ha₀ he₂ hN (hdiv0_all w₀) (hKmax_all w₀)
    (hdivN_all w') c₀ τ' (layer_card_eq_pow_minimalPeriod S v L _ w hres_w)
    hcard0 hcard'0 (layer_card_eq_pow_minimalPeriod S v L' τ' w' hw')
private theorem exists_layer_above_with_roots {ℓ : ℕ} [Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (N : ℕ) (hN : 1 ≤ N) (L : UnramifiedSepLayer F S) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    ∃ (L' : UnramifiedSepLayer F S) (_ : L.field ≤ L'.field),
      Finite (layerFiberRing F S v L' →ₐ[k] SeparableClosure k) ∧
      ∀ w' : LayerPlaces S v L', ℓ ^ N ∣ Nat.card (layerSInt F S L' ⧸ w'.1.asIdeal) - 1 := by
  intro k _; obtain ⟨E, hE, ζ, hζ⟩ := exists_mem_unramifiedSepSet_isPrimitiveRoot F hSℓ N
  let L' : UnramifiedSepLayer F S := ⟨L.field ⊔ E, sup_mem_unramifiedSepSet L.mem hE⟩
  have := instNumberFieldUnramifiedSepLayer L'
  let _ : Algebra (S.integer F) (layerSInt F S L') := instAlgebraSIntegerLayerSInt F S L'
  obtain ⟨_, _, _, hfinHom', _, _⟩ := exists_layerFiber_split (F := F) S v L' ⊥
  exact ⟨L', le_sup_left, hfinHom', fun w' ↦
    pow_dvd_residue_card_sub_one_of_isPrimitiveRoot (F := F) S hSℓ v L' hN
      (hζ.map_of_injective (IntermediateField.inclusion (le_sup_right : E ≤ L'.field)).injective)
      w'.1 w'.2⟩
private theorem exists_enlarged_layer_coboundary {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (m : ℕ) (L : UnramifiedSepLayer F S) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    have : Finite k := finite_residueField_sInteger F S v
    ∀ [Finite (layerFiberRing F S v L →ₐ[k] SeparableClosure k)]
      (c₀ : (layerFiberRing F S v L →ₐ[k] SeparableClosure k) → ZMod (ℓ ^ m)),
    ∃ (L' : UnramifiedSepLayer F S) (hLL' : L.field ≤ L'.field)
      (h : (layerFiberRing F S v L' →ₐ[k] SeparableClosure k) → ZMod (ℓ ^ m)),
      ∀ τ' : layerFiberRing F S v L' →ₐ[k] SeparableClosure k,
        h (((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') - h τ' =
          c₀ (τ'.comp (layerFiberInc (F := F) S v hLL')) := by
  intro k _ _ hfinHom₁ c₀
  obtain ⟨L₀, hLL₀, _, hdiv0_pow⟩ := exists_layer_above_with_roots (F := F) S hSℓ v 1 le_rfl L
  have : Finite (LayerPlaces S v L₀) := finite_primesOverSInteger F S v L₀
  obtain ⟨Kmax, hKmax⟩ := exists_finite_bound fun u : LayerPlaces S v L₀ ↦
    multiplicity ℓ (Nat.card (layerSInt F S L₀ ⧸ u.1.asIdeal) - 1)
  obtain ⟨L', hL₀L', hfinHom', hdivN⟩ := exists_layer_above_with_roots S hSℓ v (m + Kmax + 1)
    (by omega) L₀
  obtain ⟨h, hh⟩ := exists_coboundary_of_orbit_sum_zero (frobInvPerm (k := k))
    (fun τ' ↦ c₀ (τ'.comp (layerFiberInc (F := F) S v (hLL₀.trans hL₀L'))))
    (orbit_sum_zero_of_tower (F := F) hℓ2 S v m (m + Kmax + 1) Kmax le_rfl L L₀ L' hLL₀ hL₀L'
      (fun w₀ ↦ pow_one ℓ ▸ hdiv0_pow w₀) hKmax hdivN c₀)
  exact ⟨L', hLL₀.trans hL₀L', h, hh⟩

private abbrev FiniteAffineCov {R : Type u} [CommRing R] {r : ℕ} (C : Fin r → Type u)
    [∀ j, CommRing (C j)] [∀ j, Algebra R (C j)] : Prop :=
  ∀ q : PrimeSpectrum R, ∃ (j : Fin r) (p : PrimeSpectrum (C j)),
    PrimeSpectrum.comap (algebraMap R (C j)) p = q
private theorem etale_tensor_finField {k A M : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Field M] [Algebra k M] [Module.Finite k M] : Algebra.Etale A (A ⊗[k] M) :=
  have : Algebra.Etale k M := etale_finiteField_ext; inferInstance
private abbrev tensorAffChart (k A M : Type u) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Field M] [Algebra k M] [Module.Finite k M] : (specScheme A).Etale :=
  have := etale_tensor_finField (k := k) (A := A) (M := M); affChart A (A ⊗[k] M)
private abbrev tensorAffHom {k A M₁ M₂ : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    [Field M₁] [Algebra k M₁] [Module.Finite k M₁] [Field M₂] [Algebra k M₂] [Module.Finite k M₂]
    (ι : M₁ →ₐ[k] M₂) : tensorAffChart k A M₂ ⟶ tensorAffChart k A M₁ :=
  have := etale_tensor_finField (k := k) (A := A) (M := M₁)
  have := etale_tensor_finField (k := k) (A := A) (M := M₂)
  affHom (tensorMapRingHom (AlgHom.id k A) ι) (tensorMap_algebraMap ι)
private abbrev tensorChartHom {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    {M₁ M₂ : IntermediateField k (SeparableClosure k)} [FiniteDimensional k M₁]
    [FiniteDimensional k M₂] (ι : M₁ →ₐ[k] M₂) :
    tensorChart (A := A) M₂ ⟶ tensorChart (A := A) M₁ :=
  have := etale_tensor_finField (k := k) (A := A) (M := M₁)
  have := etale_tensor_finField (k := k) (A := A) (M := M₂)
  affHom (tensorMapRingHom (AlgHom.id k A) ι) (tensorMap_algebraMap ι)
private abbrev tensorGerm {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    (G : EtSh A) (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] :
    G.obj.obj (op (tensorChart (A := A) M)) →+
      FieldEtaleStalk k
        (((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj G) :=
  (((fieldPoint k).toPresheafFiber (fieldChart k M) (fieldChartPt k M)
    (((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj G).obj).hom).comp
      (G.obj.map (pbTensorIso (A := A) M).hom.op).hom
private theorem clopenIdempotent_orth_sum_opaque {k A B M₁ α : Type u} [Field k] [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] [Field M₁] [Algebra k M₁] [Fintype α] [DecidableEq α]
    (fBA : B →ₐ[k] A) (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) :
    let e₁ (τ : α) := Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single τ 1))
    (∀ τ₁ τ₂, τ₁ ≠ τ₂ → e₁ τ₁ * e₁ τ₂ = 0) ∧ (∑ τ, e₁ τ = 1) := by
  intro e₁; refine ⟨fun τ₁ τ₂ hne ↦ ?_, ?_⟩
  · dsimp only [e₁]; rw [← map_mul, ← eB₁.symm.map_mul, (show Pi.single (M := fun _ ↦ M₁) τ₁ 1 *
      Pi.single τ₂ 1 = 0 by funext τ; by_cases h1 : τ = τ₁ <;> simp [h1, hne]),
      eB₁.symm.map_zero, map_zero]
  · dsimp only [e₁]; rw [← map_sum, ← map_sum eB₁.symm,
      show (∑ τ : α, Pi.single (M := fun _ ↦ M₁) τ 1) = 1 by funext τ; simp [Finset.sum_apply],
      eB₁.symm.map_one, map_one]
private theorem exists_frobDiff_germ_of_section_diff {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A] (G : EtSh A) {M M' : IntermediateField k (SeparableClosure k)}
    [FiniteDimensional k M] [FiniteDimensional k M'] [Normal k M'] (hMM' : M ≤ M')
    (s : G.obj.obj (op (tensorChart (A := A) M))) (t : G.obj.obj (op (tensorChart (A := A) M')))
    (hdiff : (G.obj.map (tensorChartHom (A := A)
        ((absoluteFrobenius k).restrictNormal M').toAlgHom).op).hom t - t =
      (G.obj.map (tensorChartHom (A := A) (IntermediateField.inclusion hMM')).op).hom s) :
    ∃ y, absoluteFrobenius k • y - y = tensorGerm G M s :=
  ⟨tensorGerm G M' t, ((congrArg (· - tensorGerm G M' t)
    (frobSmul_tensorChart_germ (k := k) (A := A) G M' t)).trans ((map_sub (tensorGerm G M') _
      t).symm.trans (congrArg (tensorGerm G M') hdiff))).trans
      (pull_tensorChart_germ (k := k) (A := A) G hMM' s)⟩
private def ZModEnlargeProp {k A B : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (fBA : B →ₐ[k] A) (M₁ : IntermediateField k (SeparableClosure k))
    (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁)) (n : ℕ)
    (c₀ : (B →ₐ[k] SeparableClosure k) → ZMod n) : Prop :=
  ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra k B') (fB'A : B' →ₐ[k] A)
    (M' : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M') (_ : Normal k M')
    (_ : Finite (B' →ₐ[k] SeparableClosure k)) (hM₁M' : M₁ ≤ M')
    (eB' : B' ⊗[k] M' ≃+* ((B' →ₐ[k] SeparableClosure k) → M'))
    (res : (B' →ₐ[k] SeparableClosure k) → (B →ₐ[k] SeparableClosure k))
    (h : (B' →ₐ[k] SeparableClosure k) → ZMod n),
    let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
    let _ : DecidableEq (B' →ₐ[k] SeparableClosure k) := Classical.decEq _
    FrobClopenProp fB'A ((absoluteFrobenius k).restrictNormal M').toAlgHom
      (fun τ' ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') eB' ∧
    MulClopenProp fBA fB'A (IntermediateField.inclusion hM₁M') res eB₁ eB' ∧
    ∀ τ' : B' →ₐ[k] SeparableClosure k,
      h (((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') - h τ' = c₀ (res τ')
private def HasConstZModClopenLift (k A : Type u) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (n : ℕ) : Prop :=
  ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] {r : ℕ}
    (C : Fin r → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra (A ⊗[k] M) (C j)]
    [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)], FiniteAffineCov (R := A ⊗[k] M) C →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (fBA : B →ₐ[k] A)
      (M₁ : IntermediateField k (SeparableClosure k)) (_ : FiniteDimensional k M₁)
      (_ : Normal k M₁) (_ : Finite (B →ₐ[k] SeparableClosure k)) (hMM₁ : M ≤ M₁)
      (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁)),
      let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
      ClopenChartLift fBA (IntermediateField.inclusion hMM₁) C eB₁ ∧
      ∀ c₀, ZModEnlargeProp fBA M₁ eB₁ n c₀
private theorem exists_frobDiff_constZMod_of_opaque {k A M : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A] [Field M] [Algebra k M] [Module.Finite k M] (n : ℕ) (Q : Prop)
    (s : (constZMod A n).obj.obj (op (tensorAffChart k A M)))
    (hLiftM : ∀ {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra (A ⊗[k] M) (C j)]
      [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)], FiniteAffineCov (R := A ⊗[k] M) C →
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (fBA : B →ₐ[k] A) (M₁ : Type u)
        (_ : Field M₁) (_ : Algebra k M₁) (_ : Module.Finite k M₁) (ι₁ : M →ₐ[k] M₁)
        (_ : Finite (B →ₐ[k] SeparableClosure k))
        (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁)),
        let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
        ClopenChartLift fBA ι₁ C eB₁ ∧ ∀ (c₀ : (B →ₐ[k] SeparableClosure k) → ZMod n),
          ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra k B') (fB'A : B' →ₐ[k] A) (M' : Type u)
            (_ : Field M') (_ : Algebra k M') (_ : Module.Finite k M') (ι₁' : M₁ →ₐ[k] M')
            (ι' : M →ₐ[k] M') (_ : ∀ z, ι₁' (ι₁ z) = ι' z) (σM' : M' →ₐ[k] M')
            (_ : Finite (B' →ₐ[k] SeparableClosure k))
            (eB' : B' ⊗[k] M' ≃+* ((B' →ₐ[k] SeparableClosure k) → M'))
            (res : (B' →ₐ[k] SeparableClosure k) → (B →ₐ[k] SeparableClosure k))
            (h : (B' →ₐ[k] SeparableClosure k) → ZMod n),
            let _ : DecidableEq (B' →ₐ[k] SeparableClosure k) := Classical.decEq _
            FrobClopenProp fB'A σM' (fun τ' ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') eB' ∧
            MulClopenProp fBA fB'A ι₁' res eB₁ eB' ∧
            (∀ τ', h (((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') - h τ' = c₀ (res τ')) ∧
            ∀ t : (constZMod A n).obj.obj (op (tensorAffChart k A M')),
              ((constZMod A n).obj.map (tensorAffHom (A := A) σM').op).hom t - t =
                ((constZMod A n).obj.map (tensorAffHom (A := A) ι').op).hom s → Q) : Q := by
  classical
  have := etale_tensor_finField (k := k) (A := A) (M := M)
  let η := CategoryTheory.toSheafify (specScheme A).smallEtaleTopology
    ((Functor.const ((specScheme A).Etaleᵒᵖ)).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))))
  obtain ⟨r, C, _, _, _, _, hcov, hCS⟩ :=
    exists_finite_affine_refinement (affChart A (A ⊗[k] M)) rfl _ (Presheaf.imageSieve_mem _ η s)
  obtain ⟨B, _, _, fBA, M₁, _, _, _, ι₁, hfinHom₁, eB₁, hLift, hEnlarge⟩ := hLiftM C hcov
  obtain ⟨B', _, _, fB'A, M', _, _, _, ι₁', ι', hι', σM', hfinHom', eB', res, h, hFrob, hMul,
    hh, hQ⟩ := hEnlarge fun τ ↦ (Classical.choose (hCS (Classical.choose (hLift τ)))).down
  let _ : Fintype (B' →ₐ[k] SeparableClosure k) := Fintype.ofFinite _
  have := etale_tensor_finField (k := k) (A := A) (M := M₁)
  have := etale_tensor_finField (k := k) (A := A) (M := M')
  obtain ⟨he'_orth, he'_sum⟩ := clopenIdempotent_orth_sum_opaque fB'A eB'
  obtain ⟨t, hdiff⟩ := exists_glued_frobDiff_of_clopenLift (tensorMapRingHom (AlgHom.id k A) ι₁)
    (tensorMap_algebraMap ι₁) (tensorMapRingHom (AlgHom.id k A) ι₁') (tensorMap_algebraMap ι₁')
    (tensorMapRingHom (AlgHom.id k A) ι') (tensorMap_algebraMap ι')
    (fun z ↦ by induction z using TensorProduct.inductionOn with
      | tmul a m => change (a ⊗ₜ[k] (ι₁' (ι₁ m))) = a ⊗ₜ[k] (ι' m); rw [hι']
      | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy])
    (tensorMapRingHom (AlgHom.id k A) σM') (tensorMap_algebraMap σM')
    (fun τ ↦ Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single τ 1)))
    (fun τ' ↦ Algebra.TensorProduct.map fB'A (AlgHom.id k M') (eB'.symm (Pi.single τ' 1)))
    he'_orth he'_sum (fun τ' ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ') res hFrob hMul C hLift
    (AddCommGrpCat.of (ULift.{u} (ZMod n))) s hCS (fun τ' ↦ ⟨h τ'⟩) (fun τ' ↦ ULift.ext (hh τ'))
  exact hQ t hdiff
private theorem exists_frobDiff_constZMod_of_clopenLift {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A] (n : ℕ) (hClopen : HasConstZModClopenLift k A n)
    (x : FieldEtaleStalk k
      (((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj (constZMod A n))) :
    ∃ y, absoluteFrobenius k • y - y = x := by
  obtain ⟨M, _, _, s, rfl⟩ := exists_normalFieldChart_germ (k := k) (A := A) (constZMod A n) x
  refine exists_frobDiff_constZMod_of_opaque (k := k) (A := A) (M := M) n _ s fun C _ _ _ hcov ↦ ?_
  obtain ⟨B, _, _, fBA, M₁, _, _, hfinHom₁, hMM₁, eB₁, hLift, hEnlarge⟩ := hClopen M C hcov
  refine ⟨B, inferInstance, inferInstance, fBA, M₁, inferInstance, inferInstance, inferInstance,
    IntermediateField.inclusion hMM₁, hfinHom₁, eB₁, hLift, fun c₀ ↦ ?_⟩
  obtain ⟨B', _, _, fB'A, M', _, _, hfinHom', hM₁M', eB', res, h, hFrob, hMul, hh⟩ := hEnlarge c₀
  exact ⟨B', inferInstance, inferInstance, fB'A, M', inferInstance, inferInstance, inferInstance,
    IntermediateField.inclusion hM₁M', IntermediateField.inclusion (hMM₁.trans hM₁M'), fun _ ↦ rfl,
    ((absoluteFrobenius k).restrictNormal M').toAlgHom, hfinHom', eB', res, h, hFrob, hMul, hh,
    fun t ↦ exists_frobDiff_germ_of_section_diff (constZMod A n) (hMM₁.trans hM₁M') s t⟩
private theorem subsingleton_H1_of_frobDiff {k A : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] (G : EtSh A)
    [((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms]
    (h0 : let push := (specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}
      ∀ c : ContCohomology.Z1 (AbsoluteGaloisGroup k) (FieldEtaleStalk k (push.obj G)),
      ∃ y : FieldEtaleStalk k (push.obj G), absoluteFrobenius k • y - y =
        (c : AbsoluteGaloisGroup k → FieldEtaleStalk k (push.obj G)) (absoluteFrobenius k)) :
    Subsingleton (Sheaf.H G 1) := by
  let push := (specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}
  refine (exactPushforwardCohomologyAddEquiv (algebraMap k A) G 1).toEquiv.subsingleton_congr.mp <|
    (fieldEtaleCohomologyAddEquiv k (push.obj G) 1).toEquiv.subsingleton_congr.mpr <|
      (ContCohomology.explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup k)
        (FieldEtaleStalk k (push.obj G))).symm.toEquiv.subsingleton_congr.mpr
        ⟨fun a b ↦ frobEvalH1Hom_injective k _ ?_⟩
  induction a using QuotientAddGroup.induction_on with | H ca =>
  induction b using QuotientAddGroup.induction_on with | H cb =>
  obtain ⟨y, hy⟩ := h0 (ca - cb); rw [frobEvalH1Hom_mk, frobEvalH1Hom_mk]
  refine (QuotientAddGroup.eq).mpr ⟨-y, by
    rw [frobeniusDiff_apply, smul_neg, ← neg_sub', hy]
    change -(ca.1 (absoluteFrobenius k) - cb.1 (absoluteFrobenius k)) = _
    rw [neg_sub, sub_eq_add_neg, add_comm]⟩
private theorem subsingleton_H_constZMod_of_clopenLift {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A]
    [((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms]
    (n : ℕ) (hn : 0 < n) (p : ℕ) (hClopen : HasConstZModClopenLift k A n) :
    Subsingleton (Sheaf.H (constZMod A n) (p + 1)) := by
  cases p with
  | zero => exact subsingleton_H1_of_frobDiff (k := k) (constZMod A n) fun _ ↦
      exists_frobDiff_constZMod_of_clopenLift n hClopen _
  | succ q =>
    let f := specHom (algebraMap k A); let G := constZMod A n
    let push := f.smallEtalePushforward AddCommGrpCat.{u}
    have htor : IsAddTorsion (FieldEtaleStalk k (push.obj G)) := fun x ↦ by
      obtain ⟨U, u, s, rfl⟩ := (fieldPoint k).toPresheafFiber_jointly_surjective
        (P := (push.obj G).obj) x
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
      change n • ((fieldPoint k).toPresheafFiber U u (push.obj G).obj).hom s = 0
      rw [← map_nsmul, show n • s = 0 from
        nsmul_eq_zero_constZMod A n (f.smallEtaleBaseChange.obj U) s, map_zero]
    exact (exactPushforwardCohomologyAddEquiv (algebraMap k A) G (q + 2)).toEquiv.subsingleton_congr
      |>.mp ((fieldEtaleCohomologyAddEquiv k (push.obj G) (q + 2)).toEquiv.subsingleton_congr.mpr
        (subsingleton_continuousCohomology_succ_succ_of_isAddTorsion k _ htor q))
private theorem exists_enlarged_clopen_coboundary_closedFiber {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (m : ℕ) (L : UnramifiedSepLayer F S) :
    let k := S.integer F ⧸ v.asIdeal; let _ : Field k := Ideal.Quotient.field v.asIdeal
    have : Finite k := finite_residueField_sInteger F S v
    ∀ (M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M₁]
      [Finite (layerFiberRing F S v L →ₐ[k] SeparableClosure k)]
      (eB₁ : layerFiberRing F S v L ⊗[k] M₁ ≃+*
        ((layerFiberRing F S v L →ₐ[k] SeparableClosure k) → M₁))
      (_ : ∀ (b : layerFiberRing F S v L) (x : M₁)
        (τ : layerFiberRing F S v L →ₐ[k] SeparableClosure k),
        ((eB₁ (b ⊗ₜ x) τ : M₁) : SeparableClosure k) = τ b * (x : SeparableClosure k))
      (c₀ : (layerFiberRing F S v L →ₐ[k] SeparableClosure k) → ZMod (ℓ ^ m)),
      ZModEnlargeProp (layerFiberToClosed F S v L) M₁ eB₁ (ℓ ^ m) c₀ := by
  intro k _ _ M₁ _ _ eB₁ heB₁ c₀
  obtain ⟨L', hLL', h, hh⟩ := exists_enlarged_layer_coboundary (F := F) hℓ2 S hSℓ v m L c₀
  obtain ⟨M', hfin', hnorm', hfinHom', hM₁M', hSplit'⟩ := exists_layerFiber_split (F := F) S v L' M₁
  obtain ⟨eB', heB'⟩ := hSplit' M' le_rfl
  let _ : DecidableEq (layerFiberRing F S v L →ₐ[k] SeparableClosure k) := Classical.decEq _
  let _ : DecidableEq (layerFiberRing F S v L' →ₐ[k] SeparableClosure k) := Classical.decEq _
  exact ⟨layerFiberRing F S v L', inferInstance, inferInstance, layerFiberToClosed F S v L', M',
    hfin', hnorm', hfinHom', hM₁M', eB', fun τ' ↦ τ'.comp (layerFiberInc (F := F) S v hLL'), h,
    frobMap_clopenIdempotent (layerFiberToClosed F S v L') M' eB' heB',
    mul_clopenIdempotent_eq (k := k) (layerFiberToClosed F S v L) (layerFiberToClosed F S v L')
      (layerFiberInc (F := F) S v hLL')
      (AlgHom.ext fun q ↦ by obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl)
      (IntermediateField.inclusion hM₁M') M₁.val.toRingHom M'.val.toRingHom Subtype.val_injective
      (fun _ ↦ rfl) eB₁ heB₁ eB' heB', hh⟩
private theorem hasConstZModClopenLift_closedFiber {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (m : ℕ) :
    let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Finite (S.integer F ⧸ v.asIdeal) := finite_residueField_sInteger F S v
    HasConstZModClopenLift (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v) (ℓ ^ m) := by
  intro _ _ M _ _ C _ _ _ hcov
  obtain ⟨L, M₁, hfin, hnorm, hfinHom₁, hMM₁, eB₁, heB₁, hLift⟩ :=
    exists_clopen_idempotent_lift (F := F) S v M C hcov
  exact ⟨layerFiberRing F S v L, inferInstance, inferInstance, layerFiberToClosed F S v L, M₁,
    hfin, hnorm, hfinHom₁, hMM₁, eB₁, hLift,
    exists_enlarged_clopen_coboundary_closedFiber (F := F) hℓ2 S hSℓ v m L M₁ eB₁ heB₁⟩

/-- **Closed-fiber acyclicity**: for an odd prime `ℓ`, a set `S` of finite places of `F` containing
all places above `ℓ`, and any finite place `v` of `S.integer F`, the higher étale cohomology of the
closed fiber `Spec (closedFiberRing F S v)` with constant `ℤ/ℓ^m` coefficients vanishes in all
positive degrees `p + 1 ≥ 1`. -/
theorem subsingleton_H_closedFiber_constZMod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (m p : ℕ) :
    Subsingleton (Sheaf.H (constZMod (closedFiberRing F S v) (ℓ ^ m)) (p + 1)) := by
  let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (S.integer F ⧸ v.asIdeal) := finite_residueField_sInteger F S v
  have : ((specHom (algebraMap (S.integer F ⧸ v.asIdeal)
      (closedFiberRing F S v))).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    preservesEpimorphisms_closedFiberPushforward (F := F) S v
  exact subsingleton_H_constZMod_of_clopenLift (k := S.integer F ⧸ v.asIdeal)
    (A := closedFiberRing F S v) (ℓ ^ m) (pow_pos hℓ.out.pos m) p
    (hasConstZModClopenLift_closedFiber (F := F) hℓ2 S hSℓ v m)

/-- Pushforward `i_{v,*} (ℤ/n)` of the constant `ℤ/n` sheaf on the closed fiber `Spec A_v` to
`Spec (sMaximalIntegralClosure F S S)`. -/
@[expose] def closedPointConstZMod (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (n : ℕ) :
    EtSh (sMaximalIntegralClosure F S S) :=
  (closedPointPushforward (sMaximalIntegralClosure F S S) (closedFiberIdeal F S v)).obj
    (constZMod (closedFiberRing F S v) n)

/-- Every section of `closedPointConstZMod S v n` is annihilated by `n`. -/
@[simp] theorem nsmul_closedPointConstZMod (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) (n : ℕ)
    (U : (specScheme (sMaximalIntegralClosure F S S)).Etale)
    (s : (closedPointConstZMod (F := F) S v n).obj.obj (op U)) : n • s = 0 :=
  nsmul_eq_zero_constZMod (closedFiberRing F S v) n _ s

/-- **Closed-point pushforward acyclicity**: for an odd prime `ℓ`, a set `S` of finite places of `F`
containing all places above `ℓ`, and any finite place `v` of `S.integer F`, the higher étale
cohomology of `i_{v,*} (ℤ/ℓ^m)` on `Spec (sMaximalIntegralClosure F S S)` vanishes in all positive
degrees `p + 1 ≥ 1`. -/
theorem subsingleton_H_closedPointPushforward_constZMod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ p : HeightOneSpectrum (𝓞 F), p ∉ S → (ℓ : 𝓞 F) ∉ p.asIdeal)
    (v : HeightOneSpectrum (S.integer F)) (m p : ℕ) :
    Subsingleton (Sheaf.H ((closedPointPushforward (sMaximalIntegralClosure F S S)
      (closedFiberIdeal F S v)).obj (constZMod (closedFiberRing F S v) (ℓ ^ m))) (p + 1)) := by
  let q : sMaximalIntegralClosure F S S →+* closedFiberRing F S v :=
    Ideal.Quotient.mk (closedFiberIdeal F S v)
  have : ((specHom q).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    closedPointPushforward_preservesEpimorphisms (sMaximalIntegralClosure F S S)
      (closedFiberIdeal F S v)
  exact (exactPushforwardCohomologyAddEquiv q (constZMod (closedFiberRing F S v) (ℓ ^ m))
    (p + 1)).toEquiv.subsingleton_congr.mpr
      (subsingleton_H_closedFiber_constZMod (F := F) hℓ2 S hSℓ v m p)

private theorem tensor_pull_eq_zero_imp {k A M₁ M₂ : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Field M₁] [Algebra k M₁] [Module.Finite k M₁] [Field M₂] [Algebra k M₂]
    [Module.Finite k M₂] (ι : M₁ →ₐ[k] M₂) (G : EtSh A)
    (s : G.obj.obj (op (tensorAffChart k A M₁)))
    (hs0 : (G.obj.map (tensorAffHom (A := A) ι).op).hom s = 0) : s = 0 := by
  have := etale_tensor_finField (k := k) (A := A) (M := M₁)
  let ψ := tensorMapRingHom (AlgHom.id k A) ι; let mT := tensorAffHom (A := A) ι
  have hψ_inj : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A) ι.toLinearMap ι.injective
  let _ : Algebra (A ⊗[k] M₁) (A ⊗[k] M₂) := ψ.toAlgebra
  have : Algebra.IsIntegral (A ⊗[k] M₁) (A ⊗[k] M₂) := ⟨fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => exact hx.add hy
    | tmul a m =>
      obtain ⟨p, hpM, hpe⟩ := (Algebra.IsIntegral.of_finite k M₂).isIntegral m
      let j : M₂ →+* A ⊗[k] M₂ := Algebra.TensorProduct.includeRight.toRingHom
      have htmul : IsIntegral (A ⊗[k] M₁) ((1 : A) ⊗ₜ[k] m) :=
        ⟨p.map (algebraMap k (A ⊗[k] M₁)), hpM.map _, by
          rw [Polynomial.eval₂_map, show (algebraMap (A ⊗[k] M₁) (A ⊗[k] M₂)).comp
            (algebraMap k (A ⊗[k] M₁)) = j.comp (algebraMap k M₂) from RingHom.ext fun c ↦ by
              change (Algebra.TensorProduct.map (AlgHom.id k A) ι) (algebraMap k _ c) =
                Algebra.TensorProduct.includeRight (algebraMap k M₂ c)
              rw [AlgHom.commutes, AlgHom.commutes]]
          exact (Polynomial.hom_eval₂ p _ j m).symm.trans ((congrArg j hpe).trans (map_zero j))⟩
      exact (show a ⊗ₜ[k] m = algebraMap (A ⊗[k] M₁) (A ⊗[k] M₂) (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] m) by
        change a ⊗ₜ[k] m = (a ⊗ₜ[k] (ι 1)) * (1 ⊗ₜ[k] m)
        rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]) ▸
          isIntegral_algebraMap.mul htmul⟩
  have hS_mem : Sieve.generate (Presieve.singleton mT) ∈
      (specScheme A).smallEtaleTopology (affChart A (A ⊗[k] M₁)) :=
    (mem_smallEtaleTopology_iff _).mpr fun p : PrimeSpectrum (A ⊗[k] M₁) ↦ by
      obtain ⟨Q, _, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A ⊗[k] M₁)
        (S := A ⊗[k] M₂) p.asIdeal ⊥ (by
          rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
          exact ((RingHom.injective_iff_ker_eq_bot ψ).mp hψ_inj).symm ▸ bot_le)
      exact ⟨_, mT, ⟨Q, hQp⟩, Sieve.le_generate _ _ _ (Presieve.singleton_self mT),
        PrimeSpectrum.ext hQu⟩
  have hEq : mkZHom s = mkZHom (0 : G.obj.obj (op (tensorAffChart k A M₁))) :=
    (G.property (AddCommGrpCat.of (ULift.{u} ℤ)) _ hS_mem).isSeparatedFor.ext fun V g hg ↦ by
      rcases hg with ⟨_, u, _, ⟨⟩, rfl⟩
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ ?_)
      change (G.obj.map (u ≫ mT).op).hom (k.down • s) = (G.obj.map (u ≫ mT).op).hom (k.down • 0)
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_zsmul, hs0, smul_zero,
        map_zero, smul_zero, map_zero]
  simpa [mkZHom] using ConcreteCategory.congr_hom hEq ⟨1⟩
private theorem eq_zero_of_germ_zero {k A : Type u} [Field k] [Finite k] [CommRing A] [Algebra k A]
    (G : EtSh A) (M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M₁]
    (S_tot : G.obj.obj (op (tensorChart (A := A) M₁)))
    (hS_germ : tensorGerm G M₁ S_tot = 0) : S_tot = 0 := by
  let f := specHom (algebraMap k A); let push := f.smallEtalePushforward AddCommGrpCat.{u}
  let s₀ : (push.obj G).obj.obj (op (fieldChart k M₁)) :=
    (G.obj.map (pbTensorIso (A := A) M₁).hom.op).hom S_tot
  obtain ⟨W, hW, wW, hww, hsw⟩ := ((fieldPoint k).toPresheafFiber_eq_iff' (P := (push.obj G).obj)
    (X := fieldChart k M₁) (x := fieldChartPt k M₁) s₀ 0).mp (hS_germ.trans (map_zero _).symm)
  obtain ⟨Lw, _, _, _, _, hetW, fW, embW, hfW⟩ := exists_fieldChartFactor k W wW
  let embWR : Lw →ₐ[k] embW.fieldRange :=
    { toFun := fun z ↦ ⟨embW z, ⟨z, rfl⟩⟩, map_one' := Subtype.ext (map_one embW)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul embW _ _), map_zero' := Subtype.ext (map_zero embW)
      map_add' := fun _ _ ↦ Subtype.ext (map_add embW _ _)
      commutes' := fun c ↦ Subtype.ext (embW.commutes c) }
  have : FiniteDimensional k embW.fieldRange :=
    Module.Finite.of_surjective embWR.toLinearMap fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩
  let M₂0 := M₁ ⊔ embW.fieldRange
  have := IntermediateField.finiteDimensional_sup M₁ embW.fieldRange
  let M₂ := IntermediateField.normalClosure k M₂0 (SeparableClosure k)
  have := _root_.normalClosure.is_finiteDimensional k M₂0 (SeparableClosure k)
  have hM₁M₂ : M₁ ≤ M₂ := le_sup_left.trans (IntermediateField.le_normalClosure M₂0)
  let hLM₂ : Lw →ₐ[k] M₂ := (IntermediateField.inclusion
    (le_sup_right.trans (IntermediateField.le_normalClosure M₂0))).comp embWR
  let ULw : (specScheme k).Etale := MorphismProperty.Over.mk _ (specHom (algebraMap k Lw))
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hetW))
  let gM₂L : fieldChart k M₂ ⟶ ULw := MorphismProperty.Over.homMk (specHom hLM₂.toRingHom)
    ((specHom_comp _ _).trans (specHom_eq fun r ↦ hLM₂.commutes r))
  let gM₂W : fieldChart k M₂ ⟶ W := gM₂L ≫ fW
  let mF : fieldChart k M₂ ⟶ fieldChart k M₁ := MorphismProperty.Over.homMk
    (specHom (IntermediateField.inclusion hM₁M₂).toRingHom)
    ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl))
  have hgM₂_comp : gM₂W ≫ hW = mF := by
    apply MorphismProperty.Over.Hom.ext
    have hpt : (fieldPoint k).fiber.map (gM₂W ≫ hW) (fieldChartPt k M₂) = fieldChartPt k M₁ := by
      rw [Functor.map_comp, types_comp_apply, show (fieldPoint k).fiber.map gM₂W (fieldChartPt k M₂)
        = wW from (by rw [Functor.map_comp, ConcreteCategory.comp_apply]
                      exact (congrArg ((fieldPoint k).fiber.map fW) (Over.OverMorphism.ext
                        ((specHom_comp _ _).trans (specHom_eq fun _ ↦ rfl)))).trans hfW), hww]
    have hspec : Spec.map (CommRingCat.ofHom M₂.val.toRingHom) ≫ (gM₂W ≫ hW).left =
        Spec.map (CommRingCat.ofHom M₁.val.toRingHom) := congrArg Over.Hom.left hpt
    have hpre : ((Spec.preimage (gM₂W ≫ hW).left).hom : M₁ →+* M₂) =
        (IntermediateField.inclusion hM₁M₂).toRingHom := RingHom.ext fun z ↦ M₂.val.injective <| by
      have h2 := congrArg (fun φ : specScheme (SeparableClosure k) ⟶ specScheme M₁ ↦
        (Spec.preimage φ).hom z) ((Spec.map_comp _ _).trans ((congrArg
          (Spec.map (CommRingCat.ofHom M₂.val.toRingHom) ≫ ·) (Spec.map_preimage _)).trans hspec))
      rwa [Spec.preimage_map, Spec.preimage_map] at h2
    exact (Spec.map_preimage _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext hpre))
  have h1 := congrArg ((push.obj G).obj.map gM₂W.op).hom hsw
  rw [map_zero, map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    hgM₂_comp] at h1
  let mT₁₂ := tensorChartHom (A := A) (IntermediateField.inclusion hM₁M₂)
  have hB : (G.obj.map (f.smallEtaleBaseChange.map mF ≫ (pbTensorIso (A := A) M₁).hom).op).hom
      S_tot = (G.obj.map (f.smallEtaleBaseChange.map mF).op).hom
        ((G.obj.map (pbTensorIso (A := A) M₁).hom.op).hom S_tot) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  have h1' : (G.obj.map (pbTensorIso (A := A) M₂).hom.op).hom ((G.obj.map mT₁₂.op).hom S_tot) = 0 :=
    (by rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] : _ =
      (G.obj.map ((pbTensorIso (A := A) M₂).hom ≫ mT₁₂).op).hom S_tot).trans
      ((congrArg (fun φ : _ ⟶ _ ↦ (G.obj.map φ.op).hom S_tot)
        (pbTensorIso_naturality (A := A) (IntermediateField.inclusion hM₁M₂)).symm).trans
        (hB.trans h1))
  exact tensor_pull_eq_zero_imp (IntermediateField.inclusion hM₁M₂) G S_tot <| by
    have h3 := congrArg (G.obj.map (pbTensorIso (A := A) M₂).inv.op).hom h1'
    rwa [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id,
      op_id, CategoryTheory.Functor.map_id] at h3
private theorem clopenIdempotent_props {k A B M₁ α : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field M₁] [Algebra k M₁] [Fintype α] [DecidableEq α]
    (fBA : B →ₐ[k] A) (hfBA_inj : Function.Injective fBA) (eB₁ : B ⊗[k] M₁ ≃+* (α → M₁)) :
    let e₁ (τ : α) := Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single τ 1))
    (∀ τ₁ τ₂, τ₁ ≠ τ₂ → e₁ τ₁ * e₁ τ₂ = 0) ∧ (∑ τ, e₁ τ = 1) ∧
      (∀ τ, e₁ τ * e₁ τ = e₁ τ) ∧ (∀ τ, e₁ τ ≠ 0) := by
  intro e₁; obtain ⟨h1, h2⟩ := clopenIdempotent_orth_sum_opaque fBA eB₁
  refine ⟨h1, h2, fun τ ↦ by
    dsimp only [e₁]; rw [← map_mul, ← eB₁.symm.map_mul]; congr 2; funext τ'
    by_cases h : τ' = τ <;> simp [h], fun τ h0 ↦ by
    simpa using congrFun (congrArg eB₁ ((Module.Flat.rTensor_preserves_injective_linearMap (M := M₁)
      fBA.toLinearMap hfBA_inj) (h0.trans (map_zero _).symm))) τ⟩
private theorem minimalPeriod_dvd_mul_factorial {α : Type*} [Fintype α] (φ : Equiv.Perm α)
    (d_E : ℕ) (τ : α) : Function.minimalPeriod φ τ ∣ d_E * (Fintype.card α).factorial := by
  have hd_le : Function.minimalPeriod φ τ ≤ Fintype.card α := by
    simpa using Finset.card_le_card_of_injOn (fun i ↦ φ^[i] τ) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab)
  exact (Nat.dvd_factorial (Function.minimalPeriod_pos_of_mem_periodicPts
    (φ.injective.mem_periodicPts τ)) hd_le).trans (dvd_mul_left _ _)
private def HasConstIntClopenLift (k A : Type u) [Field k] [Finite k] [CommRing A]
    [Algebra k A] : Prop :=
  ∀ (M : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M] {r : ℕ}
    (C : Fin r → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra (A ⊗[k] M) (C j)]
    [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)], FiniteAffineCov (R := A ⊗[k] M) C →
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (fBA : B →ₐ[k] A)
      (_ : Function.Injective fBA) (M₁ : IntermediateField k (SeparableClosure k))
      (_ : FiniteDimensional k M₁) (_ : Normal k M₁) (_ : Finite (B →ₐ[k] SeparableClosure k))
      (hMM₁ : M ≤ M₁) (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁)),
      let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
      FrobClopenProp fBA ((absoluteFrobenius k).restrictNormal M₁).toAlgHom
        (fun τ ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ) eB₁ ∧
      ClopenChartLift fBA (IntermediateField.inclusion hMM₁) C eB₁
private theorem constInt_orbit_sum_zero {k A : Type u} [Field k] [Finite k] [CommRing A]
    [Algebra k A] (M M₁ : IntermediateField k (SeparableClosure k)) [FiniteDimensional k M]
    [FiniteDimensional k M₁] [Normal k M₁] (hMM₁ : M ≤ M₁)
    (s : (constInt A).obj.obj (op (tensorChart (A := A) M))) (d_E k_mul : ℕ)
    (hsum : ∑ i ∈ Finset.range (d_E * k_mul),
      (absoluteFrobenius k ^ i) • tensorGerm (constInt A) M s = 0) :
    ∑ i ∈ Finset.range (d_E * k_mul),
      (((constInt A).obj.map (tensorChartHom (A := A)
        ((absoluteFrobenius k).restrictNormal M₁).toAlgHom).op).hom^[i])
          (((constInt A).obj.map (tensorChartHom (A := A)
            (IntermediateField.inclusion hMM₁)).op).hom s) = 0 := by
  let G := constInt A
  let mFrob := tensorChartHom (A := A) ((absoluteFrobenius k).restrictNormal M₁).toAlgHom
  let s₁ := (G.obj.map (tensorChartHom (A := A) (IntermediateField.inclusion hMM₁)).op).hom s
  have hgerm_s₁ (i : ℕ) : (absoluteFrobenius k ^ i) • tensorGerm G M s =
      tensorGerm G M₁ (((G.obj.map mFrob.op).hom^[i]) s₁) := by
    induction i with
    | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply]
              exact (pull_tensorChart_germ (k := k) (A := A) G hMM₁ s).symm
    | succ i ih => rw [pow_succ', mul_smul, ih, Function.iterate_succ_apply']
                   exact frobSmul_tensorChart_germ (k := k) (A := A) G M₁ _
  exact eq_zero_of_germ_zero G M₁ _ (by
    rw [map_sum]; exact (Finset.sum_congr rfl fun i _ ↦ (hgerm_s₁ i).symm).trans hsum)
private theorem exists_frobDiff_constInt_of_opaque {k A M : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A] [Field M] [Algebra k M] [Module.Finite k M] (d_E : ℕ)
    (hd_E : 0 < d_E) (Q : Prop) (s : (constInt A).obj.obj (op (tensorAffChart k A M)))
    (hLiftM : ∀ {r : ℕ} (C : Fin r → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra (A ⊗[k] M) (C j)]
      [∀ j, Algebra.FinitePresentation (A ⊗[k] M) (C j)], FiniteAffineCov (R := A ⊗[k] M) C →
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (fBA : B →ₐ[k] A)
        (_ : Function.Injective fBA) (M₁ : Type u) (_ : Field M₁) (_ : Algebra k M₁)
        (_ : Module.Finite k M₁) (ι₁ : M →ₐ[k] M₁) (σM₁ : M₁ →ₐ[k] M₁)
        (_ : Finite (B →ₐ[k] SeparableClosure k))
        (eB₁ : B ⊗[k] M₁ ≃+* ((B →ₐ[k] SeparableClosure k) → M₁)),
        let _ : DecidableEq (B →ₐ[k] SeparableClosure k) := Classical.decEq _
        let _ : Fintype (B →ₐ[k] SeparableClosure k) := Fintype.ofFinite _
        FrobClopenProp fBA σM₁ (fun τ ↦ ((absoluteFrobenius k)⁻¹).toAlgHom.comp τ) eB₁ ∧
        ClopenChartLift fBA ι₁ C eB₁ ∧
        (∑ i ∈ Finset.range (d_E * (Fintype.card (B →ₐ[k] SeparableClosure k)).factorial),
          (((constInt A).obj.map (tensorAffHom (A := A) σM₁).op).hom^[i])
            (((constInt A).obj.map (tensorAffHom (A := A) ι₁).op).hom s)) = 0 ∧
        ∀ t : (constInt A).obj.obj (op (tensorAffChart k A M₁)),
          ((constInt A).obj.map (tensorAffHom (A := A) σM₁).op).hom t - t =
            ((constInt A).obj.map (tensorAffHom (A := A) ι₁).op).hom s → Q) : Q := by
  classical
  have := etale_tensor_finField (k := k) (A := A) (M := M)
  let η := CategoryTheory.toSheafify (specScheme A).smallEtaleTopology
    ((Functor.const ((specScheme A).Etaleᵒᵖ)).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  obtain ⟨r, C, _, _, _, _, hcov, hCS⟩ :=
    exists_finite_affine_refinement (affChart A (A ⊗[k] M)) rfl _ (Presheaf.imageSieve_mem _ η s)
  obtain ⟨B, _, _, fBA, hfBA_inj, M₁, _, _, _, ι₁, σM₁, hfinHom₁, eB₁, hφσ₁_e, hLift,
    hS_zero, hQ⟩ := hLiftM C hcov
  let _ : Fintype (B →ₐ[k] SeparableClosure k) := Fintype.ofFinite _
  have := etale_tensor_finField (k := k) (A := A) (M := M₁)
  obtain ⟨he₁_orth, he₁_sum, hidem₁, hne_e₁⟩ := clopenIdempotent_props fBA hfBA_inj eB₁
  obtain ⟨t, hdiff⟩ := exists_frobDiff_constInt_of_clopenLift (frobInvPerm (k := k))
    (tensorMapRingHom (AlgHom.id k A) ι₁) (tensorMap_algebraMap ι₁)
    (tensorMapRingHom (AlgHom.id k A) σM₁) (tensorMap_algebraMap σM₁)
    (fun τ ↦ Algebra.TensorProduct.map fBA (AlgHom.id k M₁) (eB₁.symm (Pi.single τ 1)))
    he₁_orth he₁_sum hφσ₁_e hidem₁ hne_e₁ C hLift s hCS
    (d_E * (Fintype.card (B →ₐ[k] SeparableClosure k)).factorial)
    (Nat.mul_pos hd_E (Nat.factorial_pos _))
    (minimalPeriod_dvd_mul_factorial (frobInvPerm (k := k)) d_E) hS_zero
  exact hQ t hdiff
private theorem exists_frobDiff_constInt_of_torsion_sum {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A] (hClopen : HasConstIntClopenLift k A)
    (x : FieldEtaleStalk k
      (((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).obj (constInt A)))
    (d_E : ℕ) (hd_E : 0 < d_E)
    (hsum : ∀ k_mul : ℕ, ∑ i ∈ Finset.range (d_E * k_mul), (absoluteFrobenius k ^ i) • x = 0) :
    ∃ y, absoluteFrobenius k • y - y = x := by
  let G := constInt A
  obtain ⟨M, _, _, s, rfl⟩ := exists_normalFieldChart_germ (k := k) (A := A) G x
  refine exists_frobDiff_constInt_of_opaque (k := k) (A := A) (M := M) d_E hd_E _ s
    fun C _ _ _ hcov ↦ ?_
  obtain ⟨B, _, _, fBA, hfBA_inj, M₁, _, _, hfinHom₁, hMM₁, eB₁, hFrob, hLift⟩ := hClopen M C hcov
  let _ : Fintype (B →ₐ[k] SeparableClosure k) := Fintype.ofFinite _
  exact ⟨B, inferInstance, inferInstance, fBA, hfBA_inj, M₁, inferInstance, inferInstance,
    inferInstance, IntermediateField.inclusion hMM₁,
    ((absoluteFrobenius k).restrictNormal M₁).toAlgHom, hfinHom₁, eB₁, hFrob, hLift,
    constInt_orbit_sum_zero M M₁ hMM₁ s d_E _ (hsum _),
    fun t ↦ exists_frobDiff_germ_of_section_diff G hMM₁ s t⟩
private theorem subsingleton_H1_constInt_of_clopenLift {k A : Type u} [Field k] [Finite k]
    [CommRing A] [Algebra k A]
    [((specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms]
    (hClopen : HasConstIntClopenLift k A) : Subsingleton (Sheaf.H (constInt A) 1) := by
  classical
  let push := (specHom (algebraMap k A)).smallEtalePushforward AddCommGrpCat.{u}
  refine subsingleton_H1_of_frobDiff (k := k) (constInt A) fun c ↦ ?_
  let cf : AbsoluteGaloisGroup k → FieldEtaleStalk k (push.obj (constInt A)) := c
  obtain ⟨hc_cont, hc_coc⟩ := ContCohomology.mem_Z1_iff.mp c.2
  obtain ⟨E, _, _, hE_sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal k (SeparableClosure k)
    (cf ⁻¹' {0})).mp (((isOpen_discrete ({0} : Set _)).preimage hc_cont).mem_nhds
      (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (groupCohomology.map_one_of_isCocycle₁ hc_coc))))
  have hE_fix : (absoluteFrobenius k) ^ Module.finrank k E ∈ E.fixingSubgroup := fun ⟨x, hx⟩ ↦ by
    have : Finite E := Module.finite_of_finite k
    let _ : Fintype k := Fintype.ofFinite k; let _ : Fintype E := Fintype.ofFinite E
    simpa [absoluteFrobenius_pow_apply, show Fintype.card E = Nat.card k ^ Module.finrank k E by
      rw [Nat.card_eq_fintype_card]; exact Module.card_eq_pow_finrank] using
        congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : E))
  have hcoc_pow (n : ℕ) : cf (absoluteFrobenius k ^ n) =
      ∑ i ∈ Finset.range n, (absoluteFrobenius k ^ i) • cf (absoluteFrobenius k) := by
    induction n with
    | zero => simpa using groupCohomology.map_one_of_isCocycle₁ hc_coc
    | succ n ih =>
      dsimp only [cf] at ih ⊢
      rw [pow_succ', Finset.sum_range_succ', pow_zero, one_smul, hc_coc _ _, ih, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦
        (mul_smul _ _ _).symm.trans (congrArg (· • _) (pow_succ' _ i).symm)
  refine exists_frobDiff_constInt_of_torsion_sum (k := k) (A := A) hClopen
    (cf (absoluteFrobenius k)) (Module.finrank k E) Module.finrank_pos fun k_mul ↦ ?_
  rw [← hcoc_pow (Module.finrank k E * k_mul), pow_mul]
  exact hE_sub (E.fixingSubgroup.pow_mem hE_fix k_mul)
private theorem hasConstIntClopenLift_closedFiber (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have : Finite (S.integer F ⧸ v.asIdeal) := finite_residueField_sInteger F S v
    HasConstIntClopenLift (S.integer F ⧸ v.asIdeal) (closedFiberRing F S v) := by
  intro _ _ M _ _ C _ _ _ hcov
  obtain ⟨L, M₁, hfin, hnorm, hfinHom₁, hMM₁, eB₁, heB₁, hLift⟩ :=
    exists_clopen_idempotent_lift (F := F) S v M C hcov
  exact ⟨layerFiberRing F S v L, inferInstance, inferInstance, layerFiberToClosed F S v L,
    layerFiberToClosed_injective F S v L, M₁, hfin, hnorm, hfinHom₁, hMM₁, eB₁,
    frobMap_clopenIdempotent (layerFiberToClosed F S v L) M₁ eB₁ heB₁, hLift⟩

/-- **Degree-one integral closed-fiber acyclicity**: for any finite place `v` of `S.integer F`,
`H^1_ét(Spec (closedFiberRing F S v), ℤ) = 0`. -/
theorem subsingleton_H1_closedFiber_constInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    Subsingleton (Sheaf.H (constInt (closedFiberRing F S v)) 1) := by
  let _ : Field (S.integer F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (S.integer F ⧸ v.asIdeal) := finite_residueField_sInteger F S v
  have : ((specHom (algebraMap (S.integer F ⧸ v.asIdeal)
      (closedFiberRing F S v))).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    preservesEpimorphisms_closedFiberPushforward (F := F) S v
  exact subsingleton_H1_constInt_of_clopenLift (k := S.integer F ⧸ v.asIdeal)
    (A := closedFiberRing F S v) (hasConstIntClopenLift_closedFiber (F := F) S v)

/-- **Degree-one integral closed-point pushforward acyclicity**: for any finite place `v` of
`S.integer F`, `H^1_ét(Spec (sMaximalIntegralClosure F S S), i_{v,*} ℤ) = 0`. -/
theorem subsingleton_H1_closedPointPushforward_constInt (S : Set (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (S.integer F)) :
    Subsingleton (Sheaf.H ((closedPointPushforward (sMaximalIntegralClosure F S S)
      (closedFiberIdeal F S v)).obj (constInt (closedFiberRing F S v))) 1) := by
  let q : sMaximalIntegralClosure F S S →+* closedFiberRing F S v :=
    Ideal.Quotient.mk (closedFiberIdeal F S v)
  have : ((specHom q).smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    closedPointPushforward_preservesEpimorphisms (sMaximalIntegralClosure F S S)
      (closedFiberIdeal F S v)
  exact (exactPushforwardCohomologyAddEquiv q (constInt (closedFiberRing F S v))
    1).toEquiv.subsingleton_congr.mpr (subsingleton_H1_closedFiber_constInt (F := F) S v)

end ClosedFiberAcyclicity

end PaperLib.NumberTheory.Iwasawa.EtaleDim.UnramifiedFiberAcyclicity
