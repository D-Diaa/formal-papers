module

public import PaperLib.Algebra.Homology.MappingFiberProduct.KoszulCup
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality Devissage Along Paired Sequences, 3-Step Filtrations, and 3-Column Spectral Pages

Reusable algebraic duality devissage (`LinearMap`) along paired short exact sequences, 3-step
filtrations, and 3-column `E₃ = E_∞` spectral sequences, together with concrete `[Nontrivial]`
witnesses over `ℤ` and `ℚ`.

## Main declarations

* **Paired short exact sequences** (`LinearMap`): `range_dualMap_eq_ker_dualMap`,
  `bijective_middle_of_outer`, `bijective_left_of_middle_right`,
  `bijective_right_of_left_middle`, `bijective_right_of_left_middle_field`.
* **3-step filtered duality devissage** (`LinearMap`): `filteredGr0Pairing`, `filteredGr1Pairing`,
  `filteredGr2Pairing`, `bijective_of_threeStepFiltered`.
* **3-column `E₃ = E_∞` spectral duality** (`LinearMap`): `kerCokerPairing`, `cokerKerPairing`,
  `kerCokerPairing_bijective`, `cokerKerPairing_bijective`.
* **Concrete `[Nontrivial]` witnesses**: `MappingFiber.cup_homotopy_int_witness`,
  `KoszulComplex.twistedKoszul3Cup12_rat_witness`, `LinearMap.threeStepFiltered_rat_witness`,
  `LinearMap.threeColumnSpectral_rat_witness`.
-/

@[expose] public section

/-! ### 4. Short-Exact, 3-Step Filtered, and 3-Column Spectral Duality Devissage -/

namespace LinearMap

section DualExactness
variable {R : Type*} [CommRing R]

/-- Left exactness of `Module.Dual R`: `range pB.dualMap = ker iB.dualMap`. -/
theorem range_dualMap_eq_ker_dualMap {B'' B B' : Type*}
    [AddCommGroup B''] [Module R B''] [AddCommGroup B] [Module R B]
    [AddCommGroup B'] [Module R B'] {iB : B'' →ₗ[R] B} {pB : B →ₗ[R] B'}
    (hpB : Function.Surjective pB) (hB : LinearMap.range iB = LinearMap.ker pB) :
    LinearMap.range pB.dualMap = LinearMap.ker iB.dualMap := by
  ext φ; constructor
  · rintro ⟨θ, rfl⟩; rw [LinearMap.mem_ker]; ext b''
    have h0 : pB (iB b'') = 0 := by rw [← LinearMap.mem_ker, ← hB]; exact ⟨b'', rfl⟩
    simp [h0]
  · intro hφ; rw [LinearMap.mem_ker] at hφ
    have hle : LinearMap.ker pB ≤ LinearMap.ker φ := by
      rw [← hB]; rintro _ ⟨b'', rfl⟩; exact LinearMap.congr_fun hφ b''
    refine ⟨(Submodule.liftQ (LinearMap.ker pB) φ hle).comp
      (pB.quotKerEquivOfSurjective hpB).symm.toLinearMap, ?_⟩
    ext b
    change Submodule.liftQ (LinearMap.ker pB) φ hle
      ((pB.quotKerEquivOfSurjective hpB).symm (pB b)) = φ b
    have hq : (pB.quotKerEquivOfSurjective hpB).symm (pB b) = Submodule.Quotient.mk b :=
      (pB.quotKerEquivOfSurjective hpB).injective (by simp)
    rw [hq]; rfl

section PairedSES
variable {A' A A'' B'' B B' : Type*}
variable [AddCommGroup A'] [Module R A'] [AddCommGroup A] [Module R A]
variable [AddCommGroup A''] [Module R A''] [AddCommGroup B''] [Module R B'']
variable [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
variable {iA : A' →ₗ[R] A} {pA : A →ₗ[R] A''} {iB : B'' →ₗ[R] B} {pB : B →ₗ[R] B'}
variable {ψ' : A' →ₗ[R] Module.Dual R B'} {ψ : A →ₗ[R] Module.Dual R B}
variable {ψ'' : A'' →ₗ[R] Module.Dual R B''}

/-- 2-out-of-3 duality (outer → middle) along paired short exact sequences. -/
theorem bijective_middle_of_outer (hpA : Function.Surjective pA)
    (hA : LinearMap.range iA = LinearMap.ker pA) (hpB : Function.Surjective pB)
    (hB : LinearMap.range iB = LinearMap.ker pB)
    (hLeft : ∀ a' b, ψ (iA a') b = ψ' a' (pB b)) (hRight : ∀ a b'', ψ a (iB b'') = ψ'' (pA a) b'')
    (hψ' : Function.Bijective ψ') (hψ'' : Function.Bijective ψ'') : Function.Bijective ψ := by
  have hpB_inj := LinearMap.dualMap_injective_of_surjective hpB
  have hdual := range_dualMap_eq_ker_dualMap hpB hB
  have hL : ∀ a', ψ (iA a') = pB.dualMap (ψ' a') := fun a' ↦ LinearMap.ext (hLeft a')
  have hR : ∀ a, iB.dualMap (ψ a) = ψ'' (pA a) := fun a ↦ LinearMap.ext (hRight a)
  constructor
  · intro a₁ a₂ h
    have hsub : ψ (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a', ha'⟩ : a₁ - a₂ ∈ LinearMap.range iA := by
      rw [hA]; exact hψ''.1 (by rw [map_zero, ← hR, hsub, map_zero])
    have ha'0 : a' = 0 := hψ'.1 (hpB_inj (by rw [map_zero, map_zero, ← hL, ha', hsub]))
    exact sub_eq_zero.mp (by rw [← ha', ha'0, map_zero])
  · intro φ
    obtain ⟨a'', ha''⟩ := hψ''.2 (iB.dualMap φ); obtain ⟨a, ha⟩ := hpA a''
    obtain ⟨θ, hθ⟩ : φ - ψ a ∈ LinearMap.range pB.dualMap := by
      rw [hdual, LinearMap.mem_ker, map_sub, hR, ha, ha'', sub_self]
    obtain ⟨a', ha'⟩ := hψ'.2 θ
    exact ⟨a + iA a', by rw [map_add, hL, ha', hθ]; abel⟩

/-- 2-out-of-3 duality (middle & right → left) along paired short exact sequences. -/
theorem bijective_left_of_middle_right (hiA : Function.Injective iA)
    (hA : LinearMap.range iA = LinearMap.ker pA) (hpB : Function.Surjective pB)
    (hB : LinearMap.range iB = LinearMap.ker pB)
    (hLeft : ∀ a' b, ψ (iA a') b = ψ' a' (pB b)) (hRight : ∀ a b'', ψ a (iB b'') = ψ'' (pA a) b'')
    (hψ : Function.Bijective ψ) (hψ'' : Function.Bijective ψ'') : Function.Bijective ψ' := by
  have hpB_inj := LinearMap.dualMap_injective_of_surjective hpB
  have hdual := range_dualMap_eq_ker_dualMap hpB hB
  have hL : ∀ a', ψ (iA a') = pB.dualMap (ψ' a') := fun a' ↦ LinearMap.ext (hLeft a')
  have hR : ∀ a, iB.dualMap (ψ a) = ψ'' (pA a) := fun a ↦ LinearMap.ext (hRight a)
  refine ⟨fun _ _ h ↦ hiA (hψ.1 (by rw [hL, hL, h])), fun θ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hψ.2 (pB.dualMap θ)
  have hker : iB.dualMap (pB.dualMap θ) = 0 := by rw [← LinearMap.mem_ker, ← hdual]; exact ⟨θ, rfl⟩
  obtain ⟨a', ha'⟩ : a ∈ LinearMap.range iA := by
    rw [hA]; exact hψ''.1 (by rw [map_zero, ← hR, ha, hker])
  exact ⟨a', hpB_inj (by rw [← hL, ha', ha])⟩

/-- 2-out-of-3 duality (left & middle → right) along paired short exact sequences. -/
theorem bijective_right_of_left_middle (hpA : Function.Surjective pA)
    (hA : LinearMap.range iA = LinearMap.ker pA) (hpB : Function.Surjective pB)
    (hB : LinearMap.range iB = LinearMap.ker pB) (hiB_dual : Function.Surjective iB.dualMap)
    (hLeft : ∀ a' b, ψ (iA a') b = ψ' a' (pB b)) (hRight : ∀ a b'', ψ a (iB b'') = ψ'' (pA a) b'')
    (hψ' : Function.Bijective ψ') (hψ : Function.Bijective ψ) : Function.Bijective ψ'' := by
  have hdual := range_dualMap_eq_ker_dualMap hpB hB
  have hL : ∀ a', ψ (iA a') = pB.dualMap (ψ' a') := fun a' ↦ LinearMap.ext (hLeft a')
  have hR : ∀ a, iB.dualMap (ψ a) = ψ'' (pA a) := fun a ↦ LinearMap.ext (hRight a)
  constructor
  · intro a₁'' a₂'' h
    obtain ⟨a₁, rfl⟩ := hpA a₁''; obtain ⟨a₂, rfl⟩ := hpA a₂''
    obtain ⟨θ, hθ⟩ : ψ (a₁ - a₂) ∈ LinearMap.range pB.dualMap := by
      rw [hdual, LinearMap.mem_ker, hR, map_sub, map_sub, h, sub_self]
    obtain ⟨a', ha'⟩ := hψ'.2 θ
    have heq : a₁ - a₂ = iA a' := hψ.1 (by rw [hL, ha', hθ])
    have hp0 : pA (a₁ - a₂) = 0 := by rw [← LinearMap.mem_ker, ← hA]; exact ⟨a', heq.symm⟩
    exact sub_eq_zero.mp (by rwa [map_sub] at hp0)
  · intro η; obtain ⟨φ, hφ⟩ := hiB_dual η; obtain ⟨a, ha⟩ := hψ.2 φ
    exact ⟨pA a, by rw [← hR, ha, hφ]⟩
end PairedSES

/-- Field specialization of `bijective_right_of_left_middle`. -/
theorem bijective_right_of_left_middle_field {K : Type*} [Field K] {A' A A'' B'' B B' : Type*}
    [AddCommGroup A'] [Module K A'] [AddCommGroup A] [Module K A]
    [AddCommGroup A''] [Module K A''] [AddCommGroup B''] [Module K B'']
    [AddCommGroup B] [Module K B] [AddCommGroup B'] [Module K B']
    {iA : A' →ₗ[K] A} {pA : A →ₗ[K] A''} {iB : B'' →ₗ[K] B} {pB : B →ₗ[K] B'}
    (hpA : Function.Surjective pA) (hA : LinearMap.range iA = LinearMap.ker pA)
    (hiB : Function.Injective iB) (hpB : Function.Surjective pB)
    (hB : LinearMap.range iB = LinearMap.ker pB)
    {ψ' : A' →ₗ[K] Module.Dual K B'} {ψ : A →ₗ[K] Module.Dual K B}
    {ψ'' : A'' →ₗ[K] Module.Dual K B''}
    (hLeft : ∀ a' b, ψ (iA a') b = ψ' a' (pB b)) (hRight : ∀ a b'', ψ a (iB b'') = ψ'' (pA a) b'')
    (hψ' : Function.Bijective ψ') (hψ : Function.Bijective ψ) : Function.Bijective ψ'' :=
  bijective_right_of_left_middle hpA hA hpB hB
    (LinearMap.dualMap_surjective_of_injective hiB) hLeft hRight hψ' hψ

section ThreeStepFiltered
variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable (ψ : A →ₗ[R] Module.Dual R B)

/-- Graded-piece `0` pairing `F⁰ →ₗ[R] (B / G¹)*` induced by `ψ` with `F⁰ ⊥ G¹`. -/
def filteredGr0Pairing (F0 : Submodule R A) (G1 : Submodule R B)
    (h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0) : F0 →ₗ[R] Module.Dual R (B ⧸ G1) where
  toFun a := Submodule.liftQ G1 (ψ a.1) (fun b hb ↦ h01 a.1 a.2 b hb)
  map_add' _ _ := by ext _; simp; rfl
  map_smul' _ _ := by ext _; simp; rfl

@[simp] theorem filteredGr0Pairing_apply (F0 : Submodule R A) (G1 : Submodule R B)
    (h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0) (a : F0) (b : B) :
    filteredGr0Pairing ψ F0 G1 h01 a (Submodule.Quotient.mk b) = ψ a.1 b := rfl

/-- Graded-piece `1` pairing `(F¹ / F⁰) →ₗ[R] (G¹ / G²)*`. -/
def filteredGr1Pairing (F0 F1 : Submodule R A) (G2 G1 : Submodule R B)
    (h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0) (h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0) :
    (F1 ⧸ F0.comap F1.subtype) →ₗ[R] Module.Dual R (G1 ⧸ G2.comap G1.subtype) :=
  Submodule.liftQ (F0.comap F1.subtype)
    { toFun := fun a ↦
        Submodule.liftQ (G2.comap G1.subtype) ((ψ a.1).comp G1.subtype)
          (fun b hb ↦ h12 a.1 a.2 b.1 hb)
      map_add' := fun _ _ ↦ by ext _; simp; rfl
      map_smul' := fun _ _ ↦ by ext _; simp; rfl }
    (fun a ha ↦ by rw [LinearMap.mem_ker]; ext b; exact h01 a.1 ha b.1 b.2)

@[simp] theorem filteredGr1Pairing_apply (F0 F1 : Submodule R A) (G2 G1 : Submodule R B)
    (h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0) (h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0)
    (a : F1) (b : G1) :
    filteredGr1Pairing ψ F0 F1 G2 G1 h01 h12
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = ψ a.1 b.1 := rfl

/-- Graded-piece `2` pairing `(A / F¹) →ₗ[R] (G²)*` induced by `ψ` with `F¹ ⊥ G²`. -/
def filteredGr2Pairing (F1 : Submodule R A) (G2 : Submodule R B)
    (h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0) : (A ⧸ F1) →ₗ[R] Module.Dual R G2 :=
  Submodule.liftQ F1
    { toFun := fun a ↦ (ψ a).comp G2.subtype
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
    (fun a ha ↦ by rw [LinearMap.mem_ker]; ext b; exact h12 a ha b.1 b.2)

@[simp] theorem filteredGr2Pairing_apply (F1 : Submodule R A) (G2 : Submodule R B)
    (h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0) (a : A) (b : G2) :
    filteredGr2Pairing ψ F1 G2 h12 (Submodule.Quotient.mk a) b = ψ a b.1 := rfl

/-- 3-step filtered duality devissage: perfectness on all three graded pieces of
`⊥ ≤ F⁰ ≤ F¹ ≤ ⊤` paired with `⊥ ≤ G² ≤ G¹ ≤ ⊤` implies perfectness of `ψ`. -/
theorem bijective_of_threeStepFiltered {F0 F1 : Submodule R A} {G2 G1 : Submodule R B}
    (hF : F0 ≤ F1) (hG : G2 ≤ G1)
    (h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0) (h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0)
    (hgr0 : Function.Bijective (filteredGr0Pairing ψ F0 G1 h01))
    (hgr1 : Function.Bijective (filteredGr1Pairing ψ F0 F1 G2 G1 h01 h12))
    (hgr2 : Function.Bijective (filteredGr2Pairing ψ F1 G2 h12)) : Function.Bijective ψ := by
  let ψ1 : F1 →ₗ[R] Module.Dual R (B ⧸ G2) := filteredGr0Pairing ψ F1 G2 h12
  let iF : F0 →ₗ[R] F1 := Submodule.inclusion hF
  let pF : F1 →ₗ[R] (F1 ⧸ F0.comap F1.subtype) := (F0.comap F1.subtype).mkQ
  let iG : (G1 ⧸ G2.comap G1.subtype) →ₗ[R] (B ⧸ G2) :=
    Submodule.liftQ (G2.comap G1.subtype) (G2.mkQ.comp G1.subtype) (fun _ hb ↦ by
      simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hb)
  let pG : (B ⧸ G2) →ₗ[R] (B ⧸ G1) := Submodule.factor hG
  have hAF : LinearMap.range iF = LinearMap.ker pF := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_range, iF, Submodule.inclusion_apply, Subtype.mk.injEq,
      Subtype.exists, exists_prop, exists_eq_right, pF, Submodule.ker_mkQ, Submodule.mem_comap,
      Submodule.coe_subtype]
  have hBG : LinearMap.range iG = LinearMap.ker pG := by
    ext q; refine Submodule.Quotient.induction_on G2 q fun b ↦ ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨q₁, hq₁⟩; refine Submodule.Quotient.induction_on _ q₁ (fun ⟨b₁, hb₁⟩ h ↦ ?_) hq₁
      change Submodule.Quotient.mk b₁ = Submodule.Quotient.mk b at h
      rw [Submodule.Quotient.eq] at h
      change Submodule.Quotient.mk b = (0 : B ⧸ G1)
      rw [Submodule.Quotient.mk_eq_zero, show b = b₁ - (b₁ - b) by abel]
      exact G1.sub_mem hb₁ (hG h)
    · change Submodule.Quotient.mk b = (0 : B ⧸ G1) at hb
      exact ⟨Submodule.Quotient.mk ⟨b, (Submodule.Quotient.mk_eq_zero G1).mp hb⟩, rfl⟩
  have hψ1 : Function.Bijective ψ1 :=
    bijective_middle_of_outer (Submodule.mkQ_surjective _) hAF (Submodule.factor_surjective hG) hBG
      (fun _ q ↦ Submodule.Quotient.induction_on G2 q fun _ ↦ rfl)
      (fun _ q₁ ↦ Submodule.Quotient.induction_on _ q₁ fun _ ↦ rfl) hgr0 hgr1
  exact bijective_middle_of_outer (Submodule.mkQ_surjective F1)
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) (Submodule.mkQ_surjective G2)
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ1 hgr2

end ThreeStepFiltered
end DualExactness

section ThreeColumnSpectralDuality

variable {K : Type*} [Field K] {U V U' V' : Type*}
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
variable {d : U →ₗ[K] V} {d' : U' →ₗ[K] V'}
variable (ψ₀ : U →ₗ[K] Module.Dual K V') (ψ₂ : V →ₗ[K] Module.Dual K U')

/-- Induced `E₃`-page pairing `ker d →ₗ[K] (coker d')*` from a transpose pair `(d, d')`. -/
def kerCokerPairing {ε : K} (hε : ε ≠ 0) (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u')) :
    LinearMap.ker d →ₗ[K] Module.Dual K (V' ⧸ LinearMap.range d') where
  toFun u := Submodule.liftQ (LinearMap.range d') (ψ₀ u.1) (by
    rintro _ ⟨u', rfl⟩
    have h0 : ε • ψ₀ u.1 (d' u') = 0 := by
      rw [← hTrans u.1 u', u.2, map_zero, LinearMap.zero_apply]
    exact (smul_eq_zero.mp h0).resolve_left hε)
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp

@[simp] theorem kerCokerPairing_apply {ε : K} (hε : ε ≠ 0)
    (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u')) (u : LinearMap.ker d) (v' : V') :
    kerCokerPairing ψ₀ ψ₂ hε hTrans u (Submodule.Quotient.mk v') = ψ₀ u.1 v' := rfl

/-- Induced `E₃`-page pairing `coker d →ₗ[K] (ker d')*` from a transpose pair `(d, d')`. -/
def cokerKerPairing {ε : K} (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u')) :
    (V ⧸ LinearMap.range d) →ₗ[K] Module.Dual K (LinearMap.ker d') :=
  Submodule.liftQ (LinearMap.range d)
    { toFun := fun v ↦ (ψ₂ v).comp (LinearMap.ker d').subtype
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
    (by
      rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨u', hu'⟩
      change ψ₂ (d u) u' = 0; rw [hTrans u u', hu', map_zero, smul_zero])

@[simp] theorem cokerKerPairing_apply {ε : K}
    (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u')) (v : V) (u' : LinearMap.ker d') :
    cokerKerPairing ψ₀ ψ₂ hTrans (Submodule.Quotient.mk v) u' = ψ₂ v u'.1 := rfl

/-- 3-column `E₃ = E_∞` duality (`ker d × coker d' → K`). -/
theorem kerCokerPairing_bijective {ε : K} (hε : ε ≠ 0)
    (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u'))
    (hψ₀ : Function.Bijective ψ₀) (hψ₂ : Function.Bijective ψ₂) :
    Function.Bijective (kerCokerPairing ψ₀ ψ₂ hε hTrans) := by
  refine ⟨fun u₁ u₂ h ↦ Subtype.ext (hψ₀.1 (by
    ext v'; exact LinearMap.congr_fun h (Submodule.Quotient.mk v'))), fun φ ↦ ?_⟩
  obtain ⟨u, hu⟩ := hψ₀.2 (φ.comp (LinearMap.range d').mkQ)
  have hdu : d u = 0 := hψ₂.1 (by
    ext u'
    rw [map_zero, LinearMap.zero_apply, hTrans u u', hu, LinearMap.comp_apply, Submodule.mkQ_apply]
    have h0 : (Submodule.Quotient.mk (d' u') : V' ⧸ LinearMap.range d') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u', rfl⟩
    rw [h0, map_zero, smul_zero])
  exact ⟨⟨u, hdu⟩, by ext v'; exact LinearMap.congr_fun hu v'⟩

/-- 3-column `E₃ = E_∞` duality (`coker d × ker d' → K`). -/
theorem cokerKerPairing_bijective {ε : K} (hε : ε ≠ 0)
    (hTrans : ∀ u u', ψ₂ (d u) u' = ε • ψ₀ u (d' u'))
    (hψ₀ : Function.Bijective ψ₀) (hψ₂ : Function.Bijective ψ₂) :
    Function.Bijective (cokerKerPairing ψ₀ ψ₂ hTrans) := by
  constructor
  · intro q₁ q₂ h
    refine Submodule.Quotient.induction_on _ q₁ (fun v₁ h ↦ ?_) h
    refine Submodule.Quotient.induction_on _ q₂ (fun v₂ h ↦ ?_) h
    rw [Submodule.Quotient.eq]
    have hle : LinearMap.ker d' ≤ LinearMap.ker (ψ₂ (v₁ - v₂)) := fun u' hu' ↦ by
      rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply]
      exact sub_eq_zero.mpr (LinearMap.congr_fun h ⟨u', hu'⟩)
    let θ : LinearMap.range d' →ₗ[K] K :=
      (Submodule.liftQ (LinearMap.ker d') (ψ₂ (v₁ - v₂)) hle).comp
        d'.quotKerEquivRange.symm.toLinearMap
    obtain ⟨θext, hθext⟩ :=
      LinearMap.dualMap_surjective_of_injective (LinearMap.range d').injective_subtype θ
    obtain ⟨u, hu⟩ := hψ₀.2 (ε⁻¹ • θext)
    refine ⟨u, hψ₂.1 (by
      ext u'
      rw [hTrans u u', hu, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hε, one_smul]
      have h1 : θext (d' u') = θ ⟨d' u', ⟨u', rfl⟩⟩ :=
        LinearMap.congr_fun hθext ⟨d' u', ⟨u', rfl⟩⟩
      rw [h1]
      change Submodule.liftQ (LinearMap.ker d') (ψ₂ (v₁ - v₂)) hle
        (d'.quotKerEquivRange.symm ⟨d' u', ⟨u', rfl⟩⟩) = ψ₂ (v₁ - v₂) u'
      have hq : d'.quotKerEquivRange.symm ⟨d' u', ⟨u', rfl⟩⟩ = Submodule.Quotient.mk u' :=
        d'.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
      rw [hq]; rfl)⟩
  · intro φ
    obtain ⟨φext, hφext⟩ :=
      LinearMap.dualMap_surjective_of_injective (LinearMap.ker d').injective_subtype φ
    obtain ⟨v, hv⟩ := hψ₂.2 φext
    exact ⟨Submodule.Quotient.mk v, by
      ext u'; change ψ₂ v u'.1 = φ u'; rw [hv]; exact LinearMap.congr_fun hφext u'⟩

end ThreeColumnSpectralDuality
end LinearMap

/-! ### 5. Concrete `[Nontrivial]` Witnesses over `ℤ` and `ℚ` -/

namespace MappingFiber

/-- Concrete `[Nontrivial]` witness over `ℤ` (the de Rham complex of `ℤ[t]/(t²)`) exhibiting
cocycles `x, y` with `cup 1 x y ≠ cup 0 x y` differing by a nonzero coboundary `d_MF (H x y)`. -/
theorem cup_homotopy_int_witness :
    let d₀ : (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) :=
      { toFun := fun v ↦ (0, 0, v.2.1), map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let cup₀ : ℤ → (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) := fun p ↦
      LinearMap.mk₂ ℤ
        (fun u v ↦ (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1,
          u.2.2 * v.1 + p.negOnePow • (u.1 * v.2.2)))
        (fun _ _ _ ↦ by ext <;> simp [Units.smul_def] <;> ring)
        (fun _ _ _ ↦ by ext <;> simp [Units.smul_def, zsmul_eq_mul] <;> ring)
        (fun _ _ _ ↦ by ext <;> simp [Units.smul_def] <;> ring)
        (fun _ _ _ ↦ by ext <;> simp [Units.smul_def, zsmul_eq_mul] <;> ring)
    let M : ℤ → Type := fun _ ↦ ℤ × ℤ × ℤ
    let d : ∀ n, M n →ₗ[ℤ] M (n + 1) := fun _ ↦ d₀
    let f : ∀ n, M n →ₗ[ℤ] M n := fun _ ↦ LinearMap.id
    let g : ∀ n, M n →ₗ[ℤ] M n := fun _ ↦ 0
    let cupM : ∀ p q, M p →ₗ[ℤ] M q →ₗ[ℤ] M (p + q) := fun p _ ↦ cup₀ p
    ∃ (x y : Obj M M 0),
      diff d d f g 0 x = 0 ∧ diff d d f g 0 y = 0 ∧
      cup cupM cupM (1 : ℤ) f g f g 0 0 x y ≠ cup cupM cupM (0 : ℤ) f g f g 0 0 x y ∧
      cup cupM cupM (1 : ℤ) f g f g 0 0 x y - cup cupM cupM (0 : ℤ) f g f g 0 0 x y =
        castEquiv (R := ℤ) (Obj M M) (sub_add_cancel (0 + 0) 1)
          (diff d d f g (0 + 0 - 1) (cupHomotopy (A₁ := M) (A₂ := M) (A₃ := M) cupM 0 0 x y)) := by
  intro d₀ cup₀ M d f g cupM
  have hx : diff d d f g 0 ((0, 0, 1), (0, 1, 0)) = 0 := by
    apply Prod.ext <;> ext <;> simp [d, d₀, f, g, M]
  have hy : diff d d f g 0 ((0, 0, 0), (1, 0, 0)) = 0 := by
    apply Prod.ext <;> ext <;> simp [d, d₀, f, g, M]
  refine ⟨((0, 0, 1), (0, 1, 0)), ((0, 0, 0), (1, 0, 0)), hx, hy, ?_, ?_⟩
  · intro h; have h2 := congrArg (fun t ↦ t.2.2.2) h
    simp [cupM, cup₀, f, g, M] at h2
  · have hleib : ∀ p q c₁ c₂, d (p + q) (cupM p q c₁ c₂) =
        castEquiv (R := ℤ) M (by omega : (p + 1) + q = p + q + 1) (cupM (p + 1) q (d p c₁) c₂) +
        p.negOnePow • castEquiv (R := ℤ) M (by omega : p + (q + 1) = p + q + 1)
          (cupM p (q + 1) c₁ (d q c₂)) := by
      rintro p q ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
      simp only [M, castEquiv_const]
      change d₀ (cup₀ p (a₁, b₁, c₁) (a₂, b₂, c₂)) =
        cup₀ (p + 1) (d₀ (a₁, b₁, c₁)) (a₂, b₂, c₂) +
          p.negOnePow • cup₀ p (a₁, b₁, c₁) (d₀ (a₂, b₂, c₂))
      ext <;> simp [d₀, cup₀, ← mul_smul, Int.units_mul_self, add_comm]
    have hsub := cup_sub_cup_of_cocycle (R := ℤ) (dA₁ := d) (dC₁ := d) (dA₂ := d) (dC₂ := d)
      (dA₃ := d) (dC₃ := d) (f₃ := f) (g₃ := g) cupM cupM (1 : ℤ) (0 : ℤ) hleib hx hy
    simpa only [sub_zero, one_smul] using hsub
end MappingFiber

namespace KoszulComplex

/-- Concrete `[Nontrivial]` witness over `ℚ` (using `ℚ[T]/(T³)` with `c = 2` and
`δ ∘ φ = 2 • (φ ∘ δ) ≠ 0`) showing `twistedKoszul3Cup12Cohomology` is genuinely nonzero. -/
theorem twistedKoszul3Cup12_rat_witness :
    let B : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) :=
      LinearMap.mk₂ ℚ
        (fun u v ↦ (u.1 * v.1, u.1 * v.2.1 + u.2.1 * v.1,
          u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1))
        (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
        (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    let δ : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) :=
      { toFun := fun u ↦ (0, u.2.1, 2 * u.2.2), map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
    let φ₂ : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) :=
      { toFun := fun u ↦ (u.1, 0, u.2.1), map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let φ₁ : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) := (2 : ℚ)⁻¹ • φ₂
    let γ : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) := LinearMap.id
    ∃ (hφγ₂ : φ₂.comp γ = γ.comp φ₂) (hδγ₂ : δ.comp γ = γ.comp δ)
      (hδφ₂ : δ.comp φ₂ = (2 : ℚ) • (φ₂.comp δ))
      (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₁ (B x y)) (hγ : ∀ x y, B (γ x) (γ y) = γ (B x y))
      (hδ : ∀ x y, δ (B x y) = B (δ x) y + B x (δ y))
      (u : LinearMap.ker (twistedKoszul3D1 (2 : ℚ) φ₁ γ δ))
      (v : LinearMap.ker (twistedKoszul3D2 (2 : ℚ) φ₂ γ δ)),
      δ.comp φ₂ ≠ 0 ∧
      twistedKoszul3Cup12Cohomology (2 : ℚ) B hφγ₂ hδγ₂ hδφ₂ hφ hγ hδ
        (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) ≠ 0 := by
  intro B δ φ₂ φ₁ γ
  have hφγ₂ : φ₂.comp γ = γ.comp φ₂ := LinearMap.ext fun _ ↦ rfl
  have hδγ₂ : δ.comp γ = γ.comp δ := LinearMap.ext fun _ ↦ rfl
  have hδφ₂ : δ.comp φ₂ = (2 : ℚ) • (φ₂.comp δ) := LinearMap.ext fun _ ↦ by ext <;> simp [δ, φ₂]
  have hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₁ (B x y) := fun _ _ ↦ by
    ext <;> simp [B, φ₁, φ₂] <;> ring
  have hγ : ∀ x y, B (γ x) (γ y) = γ (B x y) := fun _ _ ↦ rfl
  have hδ : ∀ x y, δ (B x y) = B (δ x) y + B x (δ y) := fun _ _ ↦ by ext <;> simp [B, δ] <;> ring
  let u : LinearMap.ker (twistedKoszul3D1 (2 : ℚ) φ₁ γ δ) :=
    ⟨((0, 0, 0), (0, 0, 0), (1, 0, 0)), by ext <;> simp [δ, φ₁, φ₂, γ]⟩
  let v : LinearMap.ker (twistedKoszul3D2 (2 : ℚ) φ₂ γ δ) :=
    ⟨((0, 0, 0), (0, 0, 0), (1, 0, 0)), by ext <;> simp [δ, φ₂, γ]⟩
  refine ⟨hφγ₂, hδγ₂, hδφ₂, hφ, hγ, hδ, u, v, ?_, ?_⟩
  · intro h0; have h2 := congrArg (fun t ↦ t.2.2) (LinearMap.congr_fun h0 (0, 1, 0))
    norm_num [δ, φ₂] at h2
  · intro h0; rw [twistedKoszul3Cup12Cohomology_mk, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨⟨⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩, ⟨a₃, b₃, c₃⟩⟩, hw⟩ := h0
    have h1 := congrArg Prod.fst hw
    simp only [twistedKoszul3Cup12_apply, twistedKoszul3D2_apply, u, v, B, δ, φ₁, φ₂, γ,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.id_apply,
      LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.fst_add,
      Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at h1
    ring_nf at h1; norm_num at h1
end KoszulComplex

namespace LinearMap

/-- Concrete `[Nontrivial]` 3-step filtered duality witness on `ℚ × ℚ × ℚ`. -/
theorem threeStepFiltered_rat_witness :
    let ψ : (ℚ × ℚ × ℚ) →ₗ[ℚ] Module.Dual ℚ (ℚ × ℚ × ℚ) :=
      LinearMap.mk₂ ℚ (fun x y ↦ x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    let F0 : Submodule ℚ (ℚ × ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ (ℚ × ℚ))
    let F1 : Submodule ℚ (ℚ × ℚ × ℚ) :=
      LinearMap.ker ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
    let G1 : Submodule ℚ (ℚ × ℚ × ℚ) := LinearMap.ker (LinearMap.fst ℚ ℚ (ℚ × ℚ))
    let G2 : Submodule ℚ (ℚ × ℚ × ℚ) :=
      G1 ⊓ LinearMap.ker ((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
    Function.Bijective ψ ∧ (∃ x ∈ F0, x ≠ 0) ∧ (∃ x ∈ F1, x ∉ F0) ∧ (∃ y ∈ G2, y ≠ 0) := by
  intro ψ F0 F1 G1 G2
  have hF : F0 ≤ F1 := fun x hx ↦ by
    simp only [F0, F1, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply] at hx ⊢
    rw [hx]; rfl
  have hG : G2 ≤ G1 := inf_le_left
  have h01 : ∀ a ∈ F0, ∀ b ∈ G1, ψ a b = 0 := fun ⟨a₁, a₂, a₃⟩ ha ⟨b₁, b₂, b₃⟩ hb ↦ by
    have ha1 : a₂ = 0 := (Prod.mk_eq_zero.mp ha).1; have ha2 : a₃ = 0 := (Prod.mk_eq_zero.mp ha).2
    have hb0 : b₁ = 0 := hb; simp [ψ, ha1, ha2, hb0]
  have h12 : ∀ a ∈ F1, ∀ b ∈ G2, ψ a b = 0 := fun ⟨a₁, a₂, a₃⟩ ha ⟨b₁, b₂, b₃⟩ ⟨hb1, hb2⟩ ↦ by
    have ha' : a₃ = 0 := ha; have hb1' : b₁ = 0 := hb1; have hb2' : b₂ = 0 := hb2
    simp [ψ, ha', hb1', hb2']
  have hgr0 : Function.Bijective (filteredGr0Pairing ψ F0 G1 h01) := by
    refine ⟨fun ⟨⟨a₁, b₁, c₁⟩, ha⟩ ⟨⟨a₂, b₂, c₂⟩, hb⟩ h ↦ ?_, fun φ ↦ ?_⟩
    · simp only [F0, LinearMap.mem_ker, LinearMap.snd_apply, Prod.mk_eq_zero] at ha hb
      have h0 : a₁ = a₂ := by
        simpa [ψ] using LinearMap.congr_fun h (Submodule.Quotient.mk (1, 0, 0))
      exact Subtype.ext (by ext <;> simp [h0, ha.1, ha.2, hb.1, hb.2])
    · refine ⟨⟨(φ (Submodule.Quotient.mk (1, 0, 0)), 0, 0), rfl⟩, ?_⟩
      apply LinearMap.ext; intro q; refine Submodule.Quotient.induction_on G1 q fun ⟨a, b, c⟩ ↦ ?_
      have hb : Submodule.Quotient.mk (p := G1) (a, b, c) =
          a • Submodule.Quotient.mk (1, 0, 0) := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]; simp [G1]
      rw [hb, map_smul, map_smul, filteredGr0Pairing_apply]; simp [ψ, mul_comm]
  have hgr1 : Function.Bijective (filteredGr1Pairing ψ F0 F1 G2 G1 h01 h12) := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun φ ↦ ?_⟩
    · refine Submodule.Quotient.induction_on _ q₁ (fun ⟨⟨a₁, b₁, c₁⟩, ha⟩ h ↦ ?_) h
      refine Submodule.Quotient.induction_on _ q₂ (fun ⟨⟨a₂, b₂, c₂⟩, hb⟩ h ↦ ?_) h
      have ha' : c₁ = 0 := ha; have hb' : c₂ = 0 := hb
      have h1 : b₁ = b₂ := by
        simpa [ψ] using LinearMap.congr_fun h (Submodule.Quotient.mk ⟨(0, 1, 0), rfl⟩)
      rw [Submodule.Quotient.eq]; simp [F0, h1, ha', hb']
    · refine ⟨Submodule.Quotient.mk ⟨(0, φ (Submodule.Quotient.mk ⟨(0, 1, 0), rfl⟩), 0), rfl⟩, ?_⟩
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun ⟨⟨a, b, c⟩, ha⟩ ↦ ?_
      have ha0 : a = 0 := ha
      have hb : Submodule.Quotient.mk (p := G2.comap G1.subtype) ⟨(a, b, c), ha⟩ =
          b • Submodule.Quotient.mk ⟨(0, 1, 0), rfl⟩ := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]; simp [G2, G1, ha0]
      rw [hb, map_smul, map_smul, filteredGr1Pairing_apply]; simp [ψ, mul_comm]
  have hgr2 : Function.Bijective (filteredGr2Pairing ψ F1 G2 h12) := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun φ ↦ ?_⟩
    · refine Submodule.Quotient.induction_on _ q₁ (fun ⟨a₁, b₁, c₁⟩ h ↦ ?_) h
      refine Submodule.Quotient.induction_on _ q₂ (fun ⟨a₂, b₂, c₂⟩ h ↦ ?_) h
      have h2 : c₁ = c₂ := by simpa [ψ] using LinearMap.congr_fun h ⟨(0, 0, 1), ⟨rfl, rfl⟩⟩
      rw [Submodule.Quotient.eq]; simp [F1, h2]
    · refine ⟨Submodule.Quotient.mk (0, 0, φ ⟨(0, 0, 1), ⟨rfl, rfl⟩⟩), ?_⟩
      ext ⟨⟨a, b, c⟩, ha, hb⟩; have ha0 : a = 0 := ha; have hb0 : b = 0 := hb
      have hbc : (⟨(a, b, c), ⟨ha, hb⟩⟩ : G2) = c • ⟨(0, 0, 1), ⟨rfl, rfl⟩⟩ :=
        Subtype.ext (by ext <;> simp [ha0, hb0])
      rw [hbc, map_smul, map_smul, filteredGr2Pairing_apply]; simp [ψ, mul_comm]
  exact ⟨bijective_of_threeStepFiltered ψ hF hG h01 h12 hgr0 hgr1 hgr2,
    ⟨(1, 0, 0), rfl, by decide⟩,
    ⟨(0, 1, 0), rfl, fun h ↦ by simp [F0] at h⟩,
    ⟨(0, 0, 1), ⟨rfl, rfl⟩, by decide⟩⟩

/-- Concrete `[Nontrivial]` 3-column `E₃ = E_∞` duality witness over `ℚ` on `ℚ × ℚ` with sign
`ε = -1`, nontrivial `ker d`, and nontrivial `coker d'`. -/
theorem threeColumnSpectral_rat_witness :
    let d : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun v ↦ (0, v.1), map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let d' : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun v ↦ (0, -v.1), map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let ψ : (ℚ × ℚ) →ₗ[ℚ] Module.Dual ℚ (ℚ × ℚ) :=
      LinearMap.mk₂ ℚ (fun u v ↦ u.1 * v.2 + u.2 * v.1)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    ∃ (hTrans : ∀ u u', ψ (d u) u' = (-1 : ℚ) • ψ u (d' u')),
      Function.Bijective (kerCokerPairing ψ ψ (by norm_num : (-1 : ℚ) ≠ 0) hTrans) ∧
      Function.Bijective (cokerKerPairing ψ ψ hTrans) ∧ (∃ u : LinearMap.ker d, u ≠ 0) := by
  intro d d' ψ
  have hTrans : ∀ u u', ψ (d u) u' = (-1 : ℚ) • ψ u (d' u') := fun _ _ ↦ by simp [ψ, d, d']
  have hψ : Function.Bijective ψ := by
    refine ⟨fun u₁ u₂ h ↦ Prod.ext (by simpa [ψ] using LinearMap.congr_fun h (0, 1))
      (by simpa [ψ] using LinearMap.congr_fun h (1, 0)), fun φ ↦ ⟨(φ (0, 1), φ (1, 0)), ?_⟩⟩
    ext <;> simp [ψ]
  exact ⟨hTrans, kerCokerPairing_bijective ψ ψ (by norm_num) hTrans hψ hψ,
    cokerKerPairing_bijective ψ ψ (by norm_num) hTrans hψ hψ,
    ⟨⟨(0, 1), by ext <;> simp [d]⟩, fun h ↦ by simpa using congrArg (fun t ↦ t.1.2) h⟩⟩

end LinearMap
