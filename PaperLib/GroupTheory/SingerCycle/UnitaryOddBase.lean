module

public import PaperLib.GroupTheory.Perm.PermutationBase.Defs
public import PaperLib.GroupTheory.SingerCycle.UnitaryModels

import PaperLib.GroupTheory.SingerCycle.LinearBaseSize

/-!
# Small-Base Intersections and Base-Size Bounds for Odd-Degree Unitary Singer Normalizers

Pure-proof under standard Lean axioms of exact small-base conjugate intersection theorems and
`Subgroup.baseSize` bounds
for odd-degree (`n = [L : E]` odd) unitary Singer normalizers over finite fields with a quadratic
involution (`FiniteField.IsQuadraticInvolution (starRingEnd E)`), plus transport to
`Matrix.unitaryGroup`.

## Main declarations

- `SingerCycle.hermitianTransvection`, `SingerCycle.hermitianTransvection_def`,
  `SingerCycle.hermitianTransvection_apply`, `SingerCycle.hermitianTransvection_inv_apply`
- `SingerCycle.exists_conj_inf_oddUnitarySingerNormalizer_eq_center_of_five_le`,
  `SingerCycle.exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center_of_eq_three`,
  `SingerCycle.exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center`
- `SingerCycle.baseSize_oddUnitarySingerNormalizer_le_two`,
  `SingerCycle.baseSize_oddUnitarySingerNormalizer_le_three`
- Matrix-group transport corollaries:
  `SingerCycle.exists_conj_inf_map_oddUnitarySingerNormalizer_eq_center_of_five_le`,
  `SingerCycle.exists_two_conj_inf_map_oddUnitarySingerNormalizer_eq_center`,
  `SingerCycle.baseSize_map_oddUnitarySingerNormalizer_le_two`,
  `SingerCycle.baseSize_map_oddUnitarySingerNormalizer_le_three`.
-/

@[expose] public section

namespace SingerCycle

/-! ### 1. Hermitian Transvections and Finite-Field Utilities -/

section Transvection
variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

/-- Hermitian transvection `v ↦ v + (c * Φ v u) • u` for isotropic `u` and skew-Hermitian `c`. -/
def hermitianTransvection {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm)
    {u : V} (hu : Φ u u = 0) {c : E} (hc : c + star c = 0) : hermitianUnitarySubgroup Φ :=
  ⟨{ toFun := fun v ↦ v + (c * Φ v u) • u, invFun := fun v ↦ v - (c * Φ v u) • u
     left_inv := fun v ↦ by simp [hu]
     right_inv := fun v ↦ by simp [hu]
     map_add' := fun _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
     map_smul' := fun _ _ ↦ by
       simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add,
         smul_smul]; ring_nf },
    fun v w ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hu,
        mul_zero, add_zero, star_mul']
      have huw : Φ u w = star (Φ w u) := by
        simpa [LinearMap.flip_apply, starRingEnd_apply] using (hHerm.eq u w).symm
      rw [huw]; linear_combination (Φ v u * star (Φ w u)) * hc⟩

/-- Definitional underlying function of `SingerCycle.hermitianTransvection`. -/
lemma hermitianTransvection_def {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm)
    {u : V} (hu : Φ u u = 0) {c : E} (hc : c + star c = 0) :
    ((hermitianTransvection hHerm hu hc).1 : V → V) = fun v ↦ v + (c * Φ v u) • u := rfl

@[simp, grind =]
theorem hermitianTransvection_apply {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm)
    {u : V} (hu : Φ u u = 0) {c : E} (hc : c + star c = 0) (v : V) :
    (hermitianTransvection hHerm hu hc).1 v = v + (c * Φ v u) • u := rfl

@[grind =]
theorem hermitianTransvection_inv_apply {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) {u : V} (hu : Φ u u = 0) {c : E} (hc : c + star c = 0) (v : V) :
    ((hermitianTransvection hHerm hu hc)⁻¹).1 v = v - (c * Φ v u) • u := rfl

private def hermitianReflection {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm)
    {v : V} (hv : Φ v v = 1) {c : E} (hc : c + star c + c * star c = 0) :
    hermitianUnitarySubgroup Φ :=
  have hinv (a b : E) (hab : a + b + a * b = 0) (x : V) :
      (x + (b * Φ x v) • v) + (a * Φ (x + (b * Φ x v) • v) v) • v = x := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv, mul_one,
      add_assoc, ← add_smul, show b * Φ x v + a * (Φ x v + b * Φ x v) = (a + b + a * b) * Φ x v
        by ring, hab, zero_mul, zero_smul, add_zero]
  ⟨{ toFun := fun x ↦ x + (c * Φ x v) • v, invFun := fun x ↦ x + (star c * Φ x v) • v
     left_inv := hinv (star c) c (by linear_combination hc)
     right_inv := hinv c (star c) hc
     map_add' := fun _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
     map_smul' := fun _ _ ↦ by
       simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add,
         smul_smul]; ring_nf },
    fun x y ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hv,
        mul_one, star_mul']
      have hvy : Φ v y = star (Φ y v) := by
        simpa [LinearMap.flip_apply, starRingEnd_apply] using (hHerm.eq v y).symm
      rw [hvy]; linear_combination (Φ x v * star (Φ y v)) * hc⟩
end Transvection

section FieldUtilities
variable {E L : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]

private lemma ringEquiv_mul_apply {R : Type*} [Ring R] (e₁ e₂ : R ≃+* R) (x : R) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

private lemma exists_add_star_eq_zero_ne_zero : ∃ c : E, c ≠ 0 ∧ c + star c = 0 := by
  have : Nontrivial {x : E // (starRingEnd E).relTrace hinv.involutive x = 0} :=
    Finite.one_lt_card_iff_nontrivial.mp <|
      (FiniteField.IsQuadraticInvolution.natCard_relTrace_fiber (σ := starRingEnd E) 0).symm ▸
        FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  obtain ⟨⟨c, hc⟩, hne⟩ :=
    exists_ne (⟨0, map_zero _⟩ : {x : E // (starRingEnd E).relTrace hinv.involutive x = 0})
  exact ⟨c, fun h0 ↦ hne (Subtype.ext h0),
    by simpa [RingHom.coe_relTrace_apply, starRingEnd_apply] using congrArg Subtype.val hc⟩

private lemma pow_q_pow_two_mul_finrank (x : L) :
    x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
      (2 * Module.finrank E L)) = x := by
  rw [← natCard_L_eq E L]; let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x

private lemma qFrob_pow_odd_algebraMap {r : ℕ} (hr : Odd r) (c : E) :
    (qFrobEquiv E L ^ r) (algebraMap E L c) = algebraMap E L (star c) := by
  obtain ⟨k, rfl⟩ := hr; induction k with
  | zero => simpa using qFrobEquiv_algebraMap E L c
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ringEquiv_mul_apply, ih, sq,
      ringEquiv_mul_apply, qFrobEquiv_algebraMap, qFrobEquiv_algebraMap, star_star]

omit [StarRing E] hinv [Algebra E L] in
private lemma frob_sparse_coeffs_zero {d q k : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (hL : Nat.card L = q ^ d) {f : Fin k → Fin d} (hf : Function.Injective f) {c : Fin k → L}
    (hc : ∀ w : L, ∑ t : Fin k, c t * w ^ (q ^ (f t).1) = 0) : ∀ t, c t = 0 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let P : Polynomial L := ∑ t : Fin k, Polynomial.C (c t) * Polynomial.X ^ (q ^ (f t).1)
  have hP_deg : P.natDegree ≤ q ^ (d - 1) := Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hP_zero : P = 0 := by_contra fun hP_ne ↦ by
    have hcard : q ^ d ≤ P.natDegree := calc
      q ^ d = Fintype.card L := by rw [← Nat.card_eq_fintype_card, hL]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card fun w _ ↦ by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          change Polynomial.evalRingHom w P = 0
          simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Polynomial.eval_X]; exact hc w
      _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
    have := Nat.pow_lt_pow_right (a := q) (by omega) (by omega : d - 1 < d); omega
  intro t₀
  have hcoeff := congrArg (Polynomial.lcoeff L (q ^ (f t₀).1)) hP_zero
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, map_zero] at hcoeff
  rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (hf (Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ q) heq.symm))) ht)
    (fun ht ↦ (ht (Finset.mem_univ t₀)).elim)] at hcoeff
  simpa using hcoeff

private lemma mod_sub_add_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (n + (a + b) % n - b) % n = a := by
  rcases lt_or_ge (a + b) n with h | h
  · rw [Nat.mod_eq_of_lt h, show n + (a + b) - b = n + a by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt ha]
  · rw [show (a + b) % n = a + b - n by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
      show n + (a + b - n) - b = a by omega, Nat.mod_eq_of_lt ha]

omit [StarRing E] hinv in
private lemma mem_range_algebraMap_of_pow_card_eq_self (x : L) (hx : x ^ Nat.card E = x) :
    x ∈ Set.range (algebraMap E L) := by
  let _ : Fintype E := Fintype.ofFinite E
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  let K := IntermediateField.fixedField (Subgroup.zpowers φ)
  have hK_one : Module.finrank E K = 1 :=
    Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := E) (M := L)) <| by
      have h1 := Module.finrank_mul_finrank E K L
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at h1; rwa [one_mul]
  have hxK : x ∈ K := fun ⟨_, k, hk⟩ ↦ hk ▸ Subgroup.zpowers_le.mpr
    (show φ ∈ MulAction.stabilizer Gal(L/E) x by
      change φ x = x; rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
        ← Nat.card_eq_fintype_card]; exact hx) ⟨k, rfl⟩
  rwa [IntermediateField.finrank_eq_one_iff.mp hK_one, IntermediateField.mem_bot] at hxK

private lemma exists_unitary_of_pow_q_add_one {x : L}
    (hx : x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) + 1) = 1) :
    ∃ u : unitary E, algebraMap E L (u : E) = x := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  obtain ⟨u, hu⟩ := mem_range_algebraMap_of_pow_card_eq_self x (by
    rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E),
      ← Nat.sub_add_cancel (show 1 ≤ q ^ 2 by nlinarith), pow_add,
      show q ^ 2 - 1 = (q + 1) * (q - 1) by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring,
      pow_mul, hx, one_pow, one_mul, pow_one])
  have h1 : u * star u = 1 := (algebraMap E L).injective <| by
    rw [map_mul, ← starRingEnd_apply,
      FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := starRingEnd E),
      map_pow, hu, ← pow_succ', hx, map_one]
  exact ⟨⟨u, ⟨by rwa [mul_comm], h1⟩⟩, hu⟩

private lemma center_le_map_conj {G : Type*} [Group G] {H : Subgroup G}
    (hZ : Subgroup.center G ≤ H) (g : G) :
    Subgroup.center G ≤ H.map (MulAut.conj g).toMonoidHom := fun z hz ↦
  ⟨z, hZ hz, by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [Subgroup.mem_center_iff.mp hz g]; group⟩

private lemma two_conj_of_one_conj {G : Type*} [Group G] {H : Subgroup G}
    (hZ : Subgroup.center G ≤ H)
    (h1 : ∃ g : G, H ⊓ H.map (MulAut.conj g).toMonoidHom = Subgroup.center G) :
    ∃ g₁ g₂ : G, H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓ H.map (MulAut.conj g₂).toMonoidHom =
      Subgroup.center G :=
  let ⟨g, hg⟩ := h1
  ⟨g, 1, le_antisymm (inf_le_left.trans hg.le)
    (le_inf (le_inf hZ (center_le_map_conj hZ g)) (center_le_map_conj hZ 1))⟩
end FieldUtilities

/-! ### 2. Odd-Degree Unitary Singer Normalizer Small-Base Theorems -/

section OddUnitaryBaseSize
variable {E L : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]

private lemma odd_frob_isQuadraticInvolution (hn : Odd (Module.finrank E L)) :
    FiniteField.IsQuadraticInvolution (qFrobEquiv E L ^ Module.finrank E L).toRingHom where
  involutive x := by
    change (qFrobEquiv E L ^ Module.finrank E L) ((qFrobEquiv E L ^ Module.finrank E L) x) = x
    rw [← ringEquiv_mul_apply, ← pow_add, ← two_mul, qFrobEquiv_pow_apply,
      pow_q_pow_two_mul_finrank]
  ne_id h := by
    obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hinv.ne_id
    have h1 : (qFrobEquiv E L ^ Module.finrank E L) (algebraMap E L θ) = algebraMap E L θ :=
      DFunLike.congr_fun h (algebraMap E L θ)
    rw [qFrob_pow_odd_algebraMap hn] at h1
    exact hθ (RingHom.mem_eqLocusField.mpr ((algebraMap E L).injective h1))

private lemma odd_exists_isotropic_lift (hn : Odd (Module.finrank E L))
    (hn3 : 3 ≤ Module.finrank E L) :
    ∃ (u : Lˣ) (β₀ : L),
      (u : L) * (u : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
        Module.finrank E L) = β₀ ∧
      β₀ ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L) = β₀ ∧
      Algebra.trace E L β₀ = 0 ∧ β₀ ≠ 0 ∧
      ∀ j : ℕ, 0 < j → j < Module.finrank E L → β₀ ^ (Nat.card E ^ j) ≠ β₀ := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)); set n := Module.finrank E L
  set σL : L →+* L := (qFrobEquiv E L ^ n).toRingHom
  have : FiniteField.IsQuadraticInvolution σL := odd_frob_isQuadraticInvolution hn
  set K := (starRingEnd E).eqLocusField (RingHom.id E); set L₀ := σL.eqLocusField (RingHom.id L)
  have hcardL₀ : Nat.card L₀ = q ^ n := Nat.pow_left_injective (by omega : 2 ≠ 0) <| by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σL)
    rw [natCard_L_eq E L, mul_comm 2 n, pow_mul] at hsq; exact hsq.symm
  let _ : Algebra K L₀ := (
    { toFun := fun k ↦ ⟨algebraMap E L k.1, by
        rw [RingHom.mem_eqLocusField]
        change (qFrobEquiv E L ^ n) (algebraMap E L k.1) = algebraMap E L k.1
        rw [qFrob_pow_odd_algebraMap hn, ← starRingEnd_apply, k.2, RingHom.id_apply]⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) } :
    K →+* L₀).toAlgebra
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hfin : Module.finrank K L₀ = n := by
    have h1 := Module.natCard_eq_pow_finrank (K := K) (V := L₀); rw [hcardL₀] at h1
    exact Nat.pow_right_injective hq h1.symm
  obtain ⟨β₀, htr₀, hprim₀⟩ :=
    exists_trace_eq_zero_and_forall_frob_ne (F := K) (L := L₀) (by omega : 3 ≤ Module.finrank K L₀)
  have hβ₀_fix : (β₀ : L) ^ (q ^ n) = (β₀ : L) := by
    have h := RingHom.mem_eqLocusField.mp β₀.2
    simp only [σL, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, qFrobEquiv_pow_apply,
      RingHom.id_apply] at h; exact h
  have hβ₀_ne : (β₀ : L) ≠ 0 := fun h0 ↦ hprim₀ 1 (by omega) (by omega) (Subtype.ext <| by
    change L₀.subtype (β₀ ^ (q ^ 1)) = _; rw [map_pow, pow_one]; change (β₀ : L) ^ q = (β₀ : L)
    rw [h0, zero_pow (by omega)])
  have hmod (k : ℕ) : (β₀ : L) ^ (q ^ (k % n)) = (β₀ : L) ^ (q ^ k) := by
    have hdiv (r : ℕ) : (β₀ : L) ^ (q ^ (n * r)) = (β₀ : L) := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hβ₀_fix]
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hdiv]
  have hE : Nat.card E = q ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)
  have htrE : Algebra.trace E L (β₀ : L) = 0 := (algebraMap E L).injective <| by
    rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
    have hK_sum : ∑ j ∈ Finset.range n, (β₀ : L) ^ (q ^ j) = 0 := by
      have h0 := congrArg L₀.subtype
        (by rw [htr₀, map_zero] : algebraMap K L₀ (Algebra.trace K L₀ β₀) = 0)
      rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, map_sum, map_zero] at h0
      simp only [map_pow] at h0; exact h0
    rw [← hK_sum, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_bijective (fun i : Fin n ↦ (⟨(2 * i.1) % n, Nat.mod_lt _ (by omega)⟩ :
        Fin n)) (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ Fin.ext <|
          (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_left.mpr hn).symm
            (congrArg Fin.val heq)).eq_of_lt_of_lt i₁.2 i₂.2) _ _ fun i ↦ by
      rw [hE, ← pow_mul, hmod]
  obtain ⟨u₀, hu₀⟩ := FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σL) β₀
  have hu₀_eq : u₀ * u₀ ^ (q ^ n) = (β₀ : L) := by
    have h := congrArg Subtype.val hu₀; rw [RingHom.coe_relNorm_apply] at h
    simpa only [σL, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, qFrobEquiv_pow_apply] using h
  refine ⟨Units.mk0 u₀ (fun h0 ↦ hβ₀_ne (by rw [← hu₀_eq, h0, zero_mul])), (β₀ : L), hu₀_eq,
    hβ₀_fix, htrE, hβ₀_ne, fun j hj0 hjn hfix ↦ ?_⟩
  rw [hE, ← pow_mul, ← hmod (2 * j)] at hfix
  have hmod_pos : 0 < (2 * j) % n := by_contra fun h0 ↦ absurd (Nat.le_of_dvd hj0
    ((Nat.coprime_two_left.mpr hn).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by omega))))
    (by omega)
  exact hprim₀ ((2 * j) % n) hmod_pos (by rw [hfin]; exact Nat.mod_lt _ (by omega))
    (Subtype.ext <| by change L₀.subtype (β₀ ^ (q ^ ((2 * j) % n))) = _; rw [map_pow]; exact hfix)

private lemma oddUnitary_mem_center_of_mem_scalar (hn : Odd (Module.finrank E L))
    {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hs : h.1 ∈ scalarLinearEquivSubgroup E L) :
    h ∈ Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  rw [← hermitianScalarSubgroup_eq_center (oddUnitaryForm_isSymm E L hn)
    (oddUnitaryForm_separatingLeft E L hn)]
  obtain ⟨c, hc⟩ := mem_scalarLinearEquivSubgroup_iff.mp hs
  obtain ⟨u, v, huv⟩ : ∃ u v : L, oddUnitaryForm E L hn u v ≠ 0 := by_contra fun hall ↦ by
    push Not at hall; exact one_ne_zero (oddUnitaryForm_separatingLeft E L hn 1 (hall 1))
  have hpres := h.2 u v
  rw [← hc, scalarLinearEquiv_apply, scalarLinearEquiv_apply, LinearMap.map_smulₛₗ, map_smul,
    LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hpres
  have hmul : (c : E) * star (c : E) = 1 :=
    mul_right_cancel₀ huv (by rw [mul_comm (c : E), hpres, one_mul])
  exact ⟨⟨(c : E), ⟨by rwa [mul_comm], hmul⟩⟩, Subtype.ext (LinearEquiv.ext fun x ↦ by
    rw [hermitianScalarHom_apply, ← hc, scalarLinearEquiv_apply])⟩

private lemma center_le_oddUnitarySingerNormalizer (hn : Odd (Module.finrank E L)) :
    Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) ≤
      oddUnitarySingerNormalizer E L hn := by
  rw [← hermitianScalarSubgroup_eq_center (oddUnitaryForm_isSymm E L hn)
    (oddUnitaryForm_separatingLeft E L hn)]
  exact (hermitianScalarSubgroup_le_oddUnitarySinger E L hn).trans
    (by rw [oddUnitarySingerNormalizer_def]; exact le_sup_left)

omit [StarRing E] hinv [Finite L] in
private lemma odd_prim_mul_algebraMap {β₀ : L} {c : E} (hc0 : c ≠ 0)
    (hβ₀_prim : ∀ j : ℕ, 0 < j → j < Module.finrank E L → β₀ ^ (Nat.card E ^ j) ≠ β₀) :
    ∀ j : ℕ, 0 < j → j < Module.finrank E L →
      (algebraMap E L c * β₀) ^ (Nat.card E ^ j) ≠ algebraMap E L c * β₀ := fun j hj0 hjn hfix ↦ by
  have hc_fix (r : ℕ) : c ^ (Nat.card E ^ r) = c := by
    induction r with
    | zero => simp
    | succ r ih =>
      let _ := Fintype.ofFinite E
      rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [mul_pow, ← map_pow, hc_fix] at hfix
  exact hβ₀_prim j hj0 hjn (mul_left_cancel₀ ((map_ne_zero (algebraMap E L)).mpr hc0) hfix)

omit [StarRing E] hinv in
private lemma conj_traceTransvection_coeff_eq {β : L} {htr : Algebra.trace E L β = 0}
    {h h' : L ≃ₗ[E] L} {a b : Lˣ} {j k : ℕ}
    (hj : j < Module.finrank E L) (hk : k < Module.finrank E L)
    (hh : ∀ v : L, h v = (a : L) * v ^ (Nat.card E ^ j))
    (hh' : ∀ v : L, h' v = (b : L) * v ^ (Nat.card E ^ k))
    (hconj : h * traceTransvection E L β htr = traceTransvection E L β htr * h')
    (i : Fin (Module.finrank E L)) :
    (if i.1 = j then (a : L) else 0) + (a : L) * β ^ (Nat.card E ^ i.1) =
      (if i.1 = k then (b : L) else 0) +
        (β * (b : L)) ^ (Nat.card E ^ ((Module.finrank E L + i.1 - k) % Module.finrank E L)) := by
  have hpow_mod (r : ℕ) (x : L) :
      x ^ (Nat.card E ^ (r % Module.finrank E L)) = x ^ (Nat.card E ^ r) := by
    simpa using DFunLike.congr_fun (by rw [← orderOf_frobeniusLinearEquiv E L, pow_mod_orderOf] :
      frobeniusLinearEquiv E L ^ (r % Module.finrank E L) = frobeniusLinearEquiv E L ^ r) x
  refine sub_eq_zero.mp (frob_sparse_coeffs_zero
    (by have := Finite.one_lt_card (α := E); omega)
    Module.finrank_pos (Module.natCard_eq_pow_finrank (K := E) (V := L))
    (f := id) Function.injective_id
    (c := fun t ↦ ((if t.1 = j then (a : L) else 0) + (a : L) * β ^ (Nat.card E ^ t.1)) -
      ((if t.1 = k then (b : L) else 0) +
        (β * (b : L)) ^ (Nat.card E ^ ((Module.finrank E L + t.1 - k) % Module.finrank E L))))
    (fun v ↦ ?_) i)
  have hv : h (traceTransvection E L β htr v) = traceTransvection E L β htr (h' v) :=
    DFunLike.congr_fun hconj v
  rw [traceTransvection_apply, traceTransvection_apply, hh, hh',
    ← frobeniusLinearEquiv_pow_apply E L, map_add, map_smul, frobeniusLinearEquiv_pow_apply,
    frobeniusLinearEquiv_pow_apply, one_pow, Algebra.smul_def, mul_one, mul_add, Algebra.smul_def,
    mul_one, FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hv
  have hsingle (x : L) (r : ℕ) (hr : r < Module.finrank E L) : x * v ^ (Nat.card E ^ r) =
      ∑ t : Fin (Module.finrank E L), (if t.1 = r then x else 0) * v ^ (Nat.card E ^ t.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ (if t = r then x else 0) * v ^ (Nat.card E ^ t)),
      Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_range.mpr hr)).elim)]
    simp
  simp only [id_eq, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_zero,
    ← hsingle _ j hj, ← hsingle _ k hk]
  have hL : ∑ t : Fin (Module.finrank E L),
        (a : L) * β ^ (Nat.card E ^ t.1) * v ^ (Nat.card E ^ t.1) =
      (a : L) * ∑ t : Fin (Module.finrank E L), (β * v) ^ (Nat.card E ^ t.1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, mul_assoc]
  have hR : ∑ t : Fin (Module.finrank E L), (β * ((b : L) * v ^ (Nat.card E ^ k))) ^
      (Nat.card E ^ t.1) = ∑ t : Fin (Module.finrank E L),
        (β * (b : L)) ^ (Nat.card E ^ ((Module.finrank E L + t.1 - k) % Module.finrank E L)) *
          v ^ (Nat.card E ^ t.1) := by
    let f : Fin (Module.finrank E L) → Fin (Module.finrank E L) :=
      fun t ↦ ⟨(t.1 + k) % Module.finrank E L, Nat.mod_lt _ Module.finrank_pos⟩
    refine Fintype.sum_bijective f (Finite.injective_iff_bijective.mp fun t₁ t₂ h ↦ Fin.ext <| by
      have hf := congrArg Fin.val h; dsimp only [f] at hf
      rw [← mod_sub_add_cancel t₁.2 hk, ← mod_sub_add_cancel t₂.2 hk, hf]) _ _ fun t ↦ by
        simp only [f, mod_sub_add_cancel t.2 hk, ← mul_assoc, mul_pow, ← pow_mul, ← pow_add,
          add_comm k t.1, hpow_mod (t.1 + k)]
  rw [hL, ← hR]; exact hv

omit [StarRing E] hinv in
private lemma scalar_of_conj_traceTransvection {β : L} {htr : Algebra.trace E L β = 0}
    (hβ_prim : ∀ r : ℕ, 0 < r → r < Module.finrank E L → β ^ (Nat.card E ^ r) ≠ β)
    {h h' : L ≃ₗ[E] L} {a b : Lˣ} {j k : ℕ}
    (hj : j < Module.finrank E L) (hk : k < Module.finrank E L)
    (hh : ∀ v : L, h v = (a : L) * v ^ (Nat.card E ^ j))
    (hh' : ∀ v : L, h' v = (b : L) * v ^ (Nat.card E ^ k))
    (hconj : h * traceTransvection E L β htr = traceTransvection E L β htr * h')
    (hcase : (j = k ∧ 3 ≤ Module.finrank E L) ∨ 5 ≤ Module.finrank E L) :
    h ∈ scalarLinearEquivSubgroup E L := by
  classical
  set n := Module.finrank E L; set Q := Nat.card E
  have hn3 : 3 ≤ n := by omega
  have hQ : 2 ≤ Q := Finite.one_lt_card
  have hβ0 : β ≠ 0 :=
    fun h0 ↦ hβ_prim 1 (by omega) (by omega) (by rw [h0, pow_one, zero_pow (by omega)])
  have hpow_mod (r : ℕ) (x : L) : x ^ (Q ^ (r % n)) = x ^ (Q ^ r) := by
    simpa using DFunLike.congr_fun (by
      dsimp only [n]; rw [← orderOf_frobeniusLinearEquiv E L, pow_mod_orderOf] :
      frobeniusLinearEquiv E L ^ (r % n) = frobeniusLinearEquiv E L ^ r) x
  let bad : Finset (Fin n) := {⟨j, hj⟩, ⟨k, hk⟩, ⟨(n + j - 1) % n, Nat.mod_lt _ (by omega)⟩,
    ⟨(n + k - 1) % n, Nat.mod_lt _ (by omega)⟩}
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    rcases hcase with ⟨rfl, _⟩ | h5
    · have hsub : bad ⊆ ({⟨j, hj⟩, ⟨(n + j - 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset (Fin n)) :=
        fun x hx ↦ by simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); simp at h2; omega
    · have h4 : bad.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
          (Finset.card_insert_le _ _).trans (by simp)
      omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  have hi_ne_j : i.1 ≠ j := fun h0 ↦ hi (by simp [bad, Fin.ext_iff, h0])
  have hi_ne_k : i.1 ≠ k := fun h0 ↦ hi (by simp [bad, Fin.ext_iff, h0])
  have hi1_ne (m : ℕ) (hmem : (⟨(n + m - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ bad)
      (h0 : (i.1 + 1) % n = m) : False :=
    hi (by convert hmem using 1; ext; dsimp only; rw [← h0, mod_sub_add_cancel i.2 (by omega)])
  have hi1_ne_j : (i.1 + 1) % n ≠ j := hi1_ne j (by simp [bad])
  have hi1_ne_k : (i.1 + 1) % n ≠ k := hi1_ne k (by simp [bad])
  set y : L := (β * (b : L)) ^ (Q ^ ((n - k) % n))
  have hy_pow (t : Fin n) : y ^ (Q ^ t.1) = (β * (b : L)) ^ (Q ^ ((n + t.1 - k) % n)) := by
    rw [← pow_mul, ← pow_add, ← hpow_mod]; congr 2
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [Nat.mod_eq_of_lt (by omega : n - k < n), show n - k + t.1 = n + t.1 - k by omega]
  have heq (t : Fin n) : (if t.1 = j then (a : L) else 0) + (a : L) * β ^ (Q ^ t.1) =
      (if t.1 = k then (b : L) else 0) + y ^ (Q ^ t.1) := by
    rw [hy_pow]; exact conj_traceTransvection_coeff_eq hj hk hh hh' hconj t
  have heqi : (a : L) * β ^ (Q ^ i.1) = y ^ (Q ^ i.1) := by simpa [hi_ne_j, hi_ne_k] using heq i
  have heqi1 : (a : L) * β ^ (Q ^ ((i.1 + 1) % n)) = y ^ (Q ^ ((i.1 + 1) % n)) := by
    simpa [hi1_ne_j, hi1_ne_k] using heq ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have haQ : (a : L) ^ Q = (a : L) := mul_right_cancel₀ (pow_ne_zero _ hβ0) <| by
    have h1 := congrArg (· ^ Q) heqi
    rw [mul_pow, ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ, ← hpow_mod (i.1 + 1),
      ← hpow_mod (i.1 + 1)] at h1; exact h1.trans heqi1.symm
  have haQr (r : ℕ) : (a : L) ^ (Q ^ r) = (a : L) := by
    induction r with | zero => simp | succ r ih => rw [pow_succ, pow_mul, ih, haQ]
  have hy_eq : y = (a : L) * β := (frobeniusLinearEquiv E L ^ i.1).injective <| by
    rw [frobeniusLinearEquiv_pow_apply, frobeniusLinearEquiv_pow_apply, mul_pow, haQr]
    exact heqi.symm
  have heqj : (a : L) = if j = k then (b : L) else 0 := by
    have h1 := heq ⟨j, hj⟩
    simp only [↓reduceIte, hy_eq, mul_pow, haQr] at h1; linear_combination h1
  have hjk : j = k := by by_contra hne; simp [hne] at heqj
  have hab : (a : L) = (b : L) := by simpa [hjk] using heqj
  have hβ_fix : β ^ (Q ^ ((n - j) % n)) = β := mul_left_cancel₀ a.ne_zero <| by
    calc (a : L) * β ^ (Q ^ ((n - j) % n)) = (β * (b : L)) ^ (Q ^ ((n - k) % n)) := by
          rw [← hjk, ← hab, mul_pow, haQr, mul_comm]
      _ = (a : L) * β := hy_eq
  have hj0 : j = 0 := by_contra fun hjne ↦ hβ_prim (n - j) (by omega) (by omega)
    (by rwa [Nat.mod_eq_of_lt (by omega : n - j < n)] at hβ_fix)
  obtain ⟨d, hd⟩ := mem_range_algebraMap_of_pow_card_eq_self (a : L) haQ
  exact ⟨Units.mk0 d fun h0 ↦ a.ne_zero (by rw [← hd, h0, map_zero]),
    LinearEquiv.ext fun v ↦ by simp [hh v, hj0, Algebra.smul_def, hd]⟩

private lemma oddUnitary_conj_rep (hn : Odd (Module.finrank E L)) (u : Lˣ)
    {x : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hx : x ∈ oddUnitarySingerNormalizer E L hn) :
    let q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
    ∃ (a : oddUnitarySingerUnit E L) (j : Fin (Module.finrank E L)),
      x = oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ j.1 ∧
      ∀ v : L, (mulLeftLinearEquiv E u⁻¹ * x.1 * (mulLeftLinearEquiv E u⁻¹)⁻¹) v =
        ((a.1 * u ^ (q ^ (2 * j.1) - 1) : Lˣ) : L) * v ^ (Nat.card E ^ j.1) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hE : Nat.card E = q ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  obtain ⟨⟨a, j⟩, rfl, _⟩ := oddUnitarySingerNormalizer_existsUnique_rep E L hn hx
  refine ⟨a, j, rfl, fun v ↦ ?_⟩
  have hinv_u : ((mulLeftLinearEquiv E u⁻¹)⁻¹ : L ≃ₗ[E] L) v = (u : L) * v := by
    change (mulLeftLinearEquiv E u⁻¹).symm v = _; rw [mulLeftLinearEquiv_symm_apply, inv_inv]
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, mul_apply_eq_comp, mulLeftLinearEquiv_apply,
    hinv_u, oddUnitarySingerHom_apply, oddUnitaryFrob_pow_apply]
  rw [mul_pow, hE, ← pow_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    show (u : L) ^ (q ^ (2 * j.1)) = (u : L) * (u : L) ^ (q ^ (2 * j.1) - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))],
    mul_left_comm ((u⁻¹ : Lˣ) : L), ← mul_assoc ((u⁻¹ : Lˣ) : L), ← mul_assoc ((u⁻¹ : Lˣ) : L),
    Units.inv_mul, one_mul, mul_assoc]

private lemma oddUnitary_conj_setup (hn : Odd (Module.finrank E L))
    {u : Lˣ} (hu : oddUnitaryForm E L hn (u : L) (u : L) = 0) {c : E} (hc : c + star c = 0)
    {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hhT : h ∈ (oddUnitarySingerNormalizer E L hn).map
      (MulAut.conj (hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu hc)).toMonoidHom) :
    let β : L := algebraMap E L c * ((u : L) * (u : L) ^
      (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L))
    let m : L ≃ₗ[E] L := mulLeftLinearEquiv E u⁻¹
    ∃ (htr : Algebra.trace E L β = 0) (h' : hermitianUnitarySubgroup (oddUnitaryForm E L hn)),
      h' ∈ oddUnitarySingerNormalizer E L hn ∧
      (m * h.1 * m⁻¹) * traceTransvection E L β htr =
        traceTransvection E L β htr * (m * h'.1 * m⁻¹) := by
  intro β m; let T := hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu hc
  have htr : Algebra.trace E L β = 0 := by
    rw [show β = c • ((u : L) * (u : L) ^ _) from (Algebra.smul_def c _).symm,
      map_smul, ← oddUnitaryForm_apply E L hn (u : L) (u : L), hu, smul_zero]
  have hT_conj : m * T.1 * m⁻¹ = traceTransvection E L β htr := LinearEquiv.ext fun v ↦ by
    change (u⁻¹ : Lˣ) * (((u : L) * v) + (c * oddUnitaryForm E L hn ((u : L) * v) (u : L)) •
      (u : L)) = v + Algebra.trace E L (β * v) • (1 : L)
    rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, oddUnitaryForm_apply, Algebra.smul_def,
      Algebra.smul_def, mul_one, ← mul_assoc, mul_comm ((u⁻¹ : Lˣ) : L), mul_assoc, Units.inv_mul,
      mul_one, show β * v = c • ((u : L) * v * (u : L) ^
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L)) by
        simp only [β, Algebra.smul_def]; ring, map_smul, smul_eq_mul]
  obtain ⟨h', hh', hconj⟩ := hhT
  have hTh : h.1 * T.1 = T.1 * h'.1 := by
    simpa only [Subgroup.coe_mul] using congrArg Subtype.val (mul_eq_of_eq_mul_inv hconj.symm)
  refine ⟨htr, h', hh', ?_⟩; rw [← hT_conj]
  calc (m * h.1 * m⁻¹) * (m * T.1 * m⁻¹) = m * (h.1 * T.1) * m⁻¹ := by group
    _ = m * (T.1 * h'.1) * m⁻¹ := by rw [hTh]
    _ = (m * T.1 * m⁻¹) * (m * h'.1 * m⁻¹) := by group

private lemma oddUnitary_mem_center_of_conj_scalar (hn : Odd (Module.finrank E L))
    {u : Lˣ} {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hs : mulLeftLinearEquiv E u⁻¹ * h.1 * (mulLeftLinearEquiv E u⁻¹)⁻¹ ∈
      scalarLinearEquivSubgroup E L) :
    h ∈ Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  obtain ⟨d, hd⟩ := mem_scalarLinearEquivSubgroup_iff.mp hs
  have hcomm_d : (mulLeftLinearEquiv E u⁻¹)⁻¹ * scalarLinearEquiv E L d *
      mulLeftLinearEquiv E u⁻¹ = scalarLinearEquiv E L d := by
    ext v; simp [Algebra.smul_def, mul_left_comm]
  exact oddUnitary_mem_center_of_mem_scalar hn ⟨d, by rw [← hcomm_d, hd]; group⟩

variable (E L)

/-- Single-conjugate theorem for odd `[L : E] ≥ 5`. -/
theorem exists_conj_inf_oddUnitarySingerNormalizer_eq_center_of_five_le
    (hn : Odd (Module.finrank E L)) (hn5 : 5 ≤ Module.finrank E L) :
    ∃ g : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitarySingerNormalizer E L hn ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  obtain ⟨u, _, hu_eq, _, htr₀, _, hβ₀_prim⟩ :=
    odd_exists_isotropic_lift (E := E) (L := L) hn (by omega)
  obtain ⟨c, hc0, hc⟩ := exists_add_star_eq_zero_ne_zero (E := E)
  have hu_iso : oddUnitaryForm E L hn (u : L) (u : L) = 0 := by
    rw [oddUnitaryForm_apply, hu_eq, htr₀]
  let T := hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu_iso hc
  have hβ_prim := odd_prim_mul_algebraMap hc0 hβ₀_prim; rw [← hu_eq] at hβ_prim
  refine ⟨T, le_antisymm ?_ (le_inf (center_le_oddUnitarySingerNormalizer hn)
    (center_le_map_conj (center_le_oddUnitarySingerNormalizer hn) T))⟩
  rintro h ⟨hh, hhT⟩
  obtain ⟨_, h', hh', hk_comm⟩ := oddUnitary_conj_setup hn hu_iso hc hhT
  obtain ⟨_, j, _, hk_v⟩ := oddUnitary_conj_rep hn u hh
  obtain ⟨_, k, _, hk'_v⟩ := oddUnitary_conj_rep hn u hh'
  exact oddUnitary_mem_center_of_conj_scalar hn <|
    scalar_of_conj_traceTransvection hβ_prim j.2 k.2 hk_v hk'_v hk_comm (Or.inr hn5)

variable {E L}

omit [StarRing E] hinv in
private lemma odd_three_hstep1 (hn3 : Module.finrank E L = 3)
    {h h' : L ≃ₗ[E] L} {a b : Lˣ} {j k : ℕ}
    (hj : j < Module.finrank E L) (hk : k < Module.finrank E L)
    (hh_v : ∀ v : L, h v = (a : L) * v ^ (Nat.card E ^ j))
    (hh'_v : ∀ v : L, h' v = (b : L) * v ^ (Nat.card E ^ k)) (hk_eq : k = (j + 1) % 3)
    {β : L} {htr : Algebra.trace E L β = 0} (hβ1 : β ^ Nat.card E ≠ β)
    (hcomm : h * traceTransvection E L β htr = traceTransvection E L β htr * h') :
    j = 1 ∧ ((a : L) ^ Nat.card E - (a : L)) * β ^ Nat.card E = (a : L) := by
  let _ : Fintype E := Fintype.ofFinite E
  let frob (r : ℕ) : L →+* L := (FiniteField.frobeniusAlgEquivOfAlgebraic E L ^ r).toRingHom
  have hfrob_apply (r : ℕ) (x : L) : frob r x = x ^ (Nat.card E ^ r) := by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic E L ^ r) x = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  have hfrob_pow (r s : ℕ) (x : L) :
      frob s (x ^ (Nat.card E ^ r)) = x ^ (Nat.card E ^ ((r + s) % 3)) := by
    rw [hfrob_apply, ← pow_mul, ← pow_add]
    simpa [hn3] using (DFunLike.congr_fun (by
      rw [← orderOf_frobeniusLinearEquiv E L, pow_mod_orderOf] :
      frobeniusLinearEquiv E L ^ ((r + s) % Module.finrank E L) =
        frobeniusLinearEquiv E L ^ (r + s)) x).symm
  have hβ0 : β ≠ 0 :=
    fun h0 ↦ hβ1 (by have := Finite.one_lt_card (α := E); rw [h0, zero_pow (by omega)])
  have hc (r : ℕ) (hr : r < 3) := by
    simpa only [hn3] using conj_traceTransvection_coeff_eq hj hk hh_v hh'_v hcomm ⟨r, by omega⟩
  have heq0 : (a : L) + (a : L) * β ^ (Nat.card E ^ j) = (β * (b : L)) ^ (Nat.card E ^ 2) := by
    simpa [show j ≠ k by omega, show (3 + j - k) % 3 = 2 by omega] using hc j (by omega)
  have heq1 : (a : L) * β ^ (Nat.card E ^ ((j + 1) % 3)) = (b : L) + β * (b : L) := by
    simpa [show (j + 1) % 3 ≠ j by omega, hk_eq,
      show (3 + (j + 1) % 3 - k) % 3 = 0 by omega] using hc ((j + 1) % 3) (by omega)
  have heq2 : (a : L) * β ^ (Nat.card E ^ ((j + 2) % 3)) = (β * (b : L)) ^ (Nat.card E ^ 1) := by
    simpa [show (j + 2) % 3 ≠ j by omega, show (j + 2) % 3 ≠ k by omega,
      show (3 + (j + 2) % 3 - k) % 3 = 1 by omega] using hc ((j + 2) % 3) (by omega)
  have hrel1 : ((a : L) ^ Nat.card E - (a : L)) * β ^ (Nat.card E ^ j) = (a : L) := by
    have h2q := congrArg (frob 1) heq2
    rw [map_mul, hfrob_apply, hfrob_pow, hfrob_pow, pow_one,
      show ((j + 2) % 3 + 1) % 3 = j by omega, ← heq0] at h2q; linear_combination h2q
  have hrel2 : ((a : L) ^ Nat.card E - (a : L)) * β ^ Nat.card E = (a : L) := by
    have h2q2 := congrArg (frob 2) heq2
    rw [map_mul, hfrob_apply, hfrob_pow, hfrob_pow,
      show ((j + 2) % 3 + 2) % 3 = (j + 1) % 3 by omega, show (1 + 2) % 3 = 0 by decide,
      pow_zero, pow_one] at h2q2
    have haβq := congrArg (frob 1) (mul_right_cancel₀ (pow_ne_zero _ hβ0) (by
      linear_combination β * heq1 - (1 + β) * h2q2 :
      (a : L) * β * β ^ (Nat.card E ^ ((j + 1) % 3)) =
        (a : L) ^ (Nat.card E ^ 2) * (1 + β) * β ^ (Nat.card E ^ ((j + 1) % 3))))
    rw [map_mul, map_mul, map_add, map_one, hfrob_pow, hfrob_apply, hfrob_apply, pow_one,
      show (2 + 1) % 3 = 0 by decide, pow_zero, pow_one] at haβq; linear_combination haβq
  have hβ_eq : β ^ (Nat.card E ^ j) = β ^ (Nat.card E ^ 1) := by
    rw [pow_one]; exact mul_left_cancel₀ (fun h0 ↦ a.ne_zero (by rw [← hrel2, h0, zero_mul]))
      (hrel1.trans hrel2.symm)
  refine ⟨?_, hrel2⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact absurd (by simpa using hβ_eq.symm) hβ1
  · rfl
  · have h1 := congrArg (frob 1) hβ_eq; simp only [hfrob_pow] at h1
    have h2 : β = β ^ (Nat.card E ^ 2) := by simpa using h1
    exact absurd (by simpa using hβ_eq.symm.trans h2.symm) hβ1

private lemma odd_three_inf_transvection_rep (hn : Odd (Module.finrank E L))
    (hn3 : Module.finrank E L = 3)
    {u : Lˣ} (hu : oddUnitaryForm E L hn (u : L) (u : L) = 0) {c : E} (hc : c + star c = 0)
    (hβ_prim : ∀ j : ℕ, 0 < j → j < Module.finrank E L →
      (algebraMap E L c * ((u : L) * (u : L) ^
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L))) ^
        (Nat.card E ^ j) ≠
      algebraMap E L c * ((u : L) * (u : L) ^
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L)))
    {h : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
    (hh : h ∈ oddUnitarySingerNormalizer E L hn)
    (hhT : h ∈ (oddUnitarySingerNormalizer E L hn).map
      (MulAut.conj (hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu hc)).toMonoidHom)
    (hnotZ : h ∉ Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn))) :
    let q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
    let β := algebraMap E L c * ((u : L) * (u : L) ^ (q ^ Module.finrank E L))
    (∃ a : oddUnitarySingerUnit E L,
      h = oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ 1 ∧
      (((a.1 : L) * (u : L) ^ (q ^ 2 - 1)) ^ (q ^ 2) - (a.1 : L) * (u : L) ^ (q ^ 2 - 1)) *
        β ^ (q ^ 2) = (a.1 : L) * (u : L) ^ (q ^ 2 - 1)) ∨
    (∃ a : oddUnitarySingerUnit E L,
      h⁻¹ = oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ 1 ∧
      (((a.1 : L) * (u : L) ^ (q ^ 2 - 1)) ^ (q ^ 2) - (a.1 : L) * (u : L) ^ (q ^ 2 - 1)) *
        β ^ (q ^ 2) = (a.1 : L) * (u : L) ^ (q ^ 2 - 1)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  set m : L ≃ₗ[E] L := mulLeftLinearEquiv E u⁻¹
  have hE : Nat.card E = q ^ 2 :=
    FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)
  obtain ⟨htrβ, h', hh', hk_comm⟩ := oddUnitary_conj_setup hn hu hc hhT
  obtain ⟨a, j, hj_eq, hk_v⟩ := oddUnitary_conj_rep hn u hh
  obtain ⟨_, r, _, hk'_v⟩ := oddUnitary_conj_rep hn u hh'
  have hjr : j.1 ≠ r.1 := fun heq ↦ hnotZ <| oddUnitary_mem_center_of_conj_scalar hn <|
    scalar_of_conj_traceTransvection hβ_prim j.2 r.2 hk_v hk'_v hk_comm (Or.inl ⟨heq, by omega⟩)
  have hβ1 := by simpa using hβ_prim 1 (by omega) (by omega)
  rcases (by omega : r.1 = (j.1 + 1) % 3 ∨ r.1 = (j.1 + 2) % 3) with hr1 | hr2
  · obtain ⟨hj1, hrel⟩ := odd_three_hstep1 hn3 j.2 r.2 hk_v hk'_v hr1 hβ1 hk_comm
    exact Or.inl ⟨a, by rw [hj_eq, hj1],
      by simpa only [hj1, mul_one, hE, Units.val_mul, Units.val_pow_eq_pow_val] using hrel⟩
  · obtain ⟨a', j', hj'_eq, hk_inv_v⟩ :=
      oddUnitary_conj_rep hn u ((oddUnitarySingerNormalizer E L hn).inv_mem hh)
    obtain ⟨_, r', _, hk'_inv_v⟩ :=
      oddUnitary_conj_rep hn u ((oddUnitarySingerNormalizer E L hn).inv_mem hh')
    have hinv_exp {x : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
        {c₁ c₂ : Lˣ} {t₁ t₂ : Fin (Module.finrank E L)}
        (hx1 : ∀ v : L, (m * x.1 * m⁻¹) v = (c₁ : L) * v ^ (Nat.card E ^ t₁.1))
        (hx2 : ∀ v : L, (m * (x⁻¹).1 * m⁻¹) v = (c₂ : L) * v ^ (Nat.card E ^ t₂.1)) :
        t₂.1 = (3 - t₁.1) % 3 := by
      let s := t₁.1 + t₂.1
      have hmod_f : frobeniusLinearEquiv E L ^ (s % Module.finrank E L) =
          frobeniusLinearEquiv E L ^ s := by
        rw [← orderOf_frobeniusLinearEquiv E L, pow_mod_orderOf]
      have h0 : 0 = s % Module.finrank E L := (linearSingerNormalizer_repr_unique (by omega)
        (Nat.mod_lt _ Module.finrank_pos) (a₁ := 1) (a₂ := c₁ * c₂ ^ (Nat.card E ^ t₁.1)) fun v ↦ by
          have h1 : (m * x.1 * m⁻¹) ((m * (x⁻¹).1 * m⁻¹) v) = v := by
            rw [← mul_apply_eq_comp, show (m * x.1 * m⁻¹) * (m * (x⁻¹).1 * m⁻¹) = 1 by
              rw [Subgroup.coe_inv]; group]; rfl
          rw [hx1, hx2, mul_pow, ← pow_mul, ← pow_add, add_comm t₂.1 t₁.1] at h1
          have hmod := DFunLike.congr_fun hmod_f v
          simp only [frobeniusLinearEquiv_pow_apply] at hmod
          simpa [Units.val_mul, Units.val_pow_eq_pow_val, hmod, mul_assoc] using h1.symm).2
      rw [hn3] at h0; have := t₁.2; have := t₂.2; omega
    have hj'e := hinv_exp hk_v hk_inv_v; have hr'e := hinv_exp hk'_v hk'_inv_v
    set Tβ := traceTransvection E L _ htrβ
    have hconj_inv (x : hermitianUnitarySubgroup (oddUnitaryForm E L hn)) :
        m * (x⁻¹).1 * m⁻¹ = (m * x.1 * m⁻¹)⁻¹ := by rw [Subgroup.coe_inv]; group
    have hk_comm_inv : (m * (h⁻¹).1 * m⁻¹) * Tβ = Tβ * (m * (h'⁻¹).1 * m⁻¹) := by
      rw [hconj_inv, hconj_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hk_comm, mul_assoc,
        mul_inv_cancel, mul_one]
    obtain ⟨hj'1, hrel⟩ :=
      odd_three_hstep1 hn3 j'.2 r'.2 hk_inv_v hk'_inv_v (by omega) hβ1 hk_comm_inv
    exact Or.inr ⟨a', by rw [hj'_eq, hj'1],
      by simpa only [hj'1, mul_one, hE, Units.val_mul, Units.val_pow_eq_pow_val] using hrel⟩

private lemma odd_three_q_two_exists_conj (hn : Odd (Module.finrank E L))
    (hn3 : Module.finrank E L = 3)
    (hq2 : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2)
    (hE4 : Nat.card E = 4) (hchar2E : (2 : E) = 0) (hchar2L : (2 : L) = 0)
    {β₀ : L} (hβ₀_fix : β₀ ^ 8 = β₀) (htr₀ : Algebra.trace E L β₀ = 0)
    (hβ₀_tr_sum : β₀ + β₀ ^ 2 + β₀ ^ 4 = 0) (hβ₀_ne : β₀ ≠ 0) :
    ∃ g : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitaryFrob E L hn ∉
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g).toMonoidHom := by
  have hsq (a b : L) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by linear_combination a * b * hchar2L
  have h8 (a b : L) : (a + b) ^ 8 = a ^ 8 + b ^ 8 := by
    rw [show (a + b) ^ 8 = (((a + b) ^ 2) ^ 2) ^ 2 by ring, hsq, hsq, hsq]; ring
  have htr1 : Algebra.trace E L (1 : L) = 1 := (algebraMap E L).injective <| by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hn3, map_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow]
    linear_combination hchar2L
  have htr_sq : Algebra.trace E L (β₀ ^ 2) = 0 := (algebraMap E L).injective <| by
    rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hn3, hE4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    rw [show (β₀ ^ 2) ^ 4 = β₀ ^ 8 by ring, hβ₀_fix,
      show (β₀ ^ 2) ^ (4 ^ 2) = (β₀ ^ 8) ^ 4 by ring, hβ₀_fix]; linear_combination hβ₀_tr_sum
  have hv₀8 : (1 + β₀) ^ 8 = 1 + β₀ := by rw [h8, one_pow, hβ₀_fix]
  have hv₀_unit : oddUnitaryForm E L hn (1 + β₀) (1 + β₀) = 1 := by
    rw [oddUnitaryForm_apply, hq2, hn3, show (2 : ℕ) ^ 3 = 8 by rfl, hv₀8,
      show (1 + β₀) * (1 + β₀) = 1 + β₀ ^ 2 + 2 * β₀ by ring, hchar2L, zero_mul, add_zero,
      map_add, htr1, htr_sq, add_zero]
  have h1v₀ : oddUnitaryForm E L hn 1 (1 + β₀) = 1 := by
    rw [oddUnitaryForm_apply, hq2, hn3, one_mul, show (2 : ℕ) ^ 3 = 8 by rfl, hv₀8, map_add,
      htr1, htr₀, add_zero]
  obtain ⟨ω, hω⟩ := RingHom.exists_notMem_eqLocusField hinv.ne_id
  have hω_star : star ω = ω ^ 2 := by
    rw [← starRingEnd_apply, FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
      (σ := starRingEnd E), hq2]
  have hω4 : ω ^ 4 = ω := by
    let _ := Fintype.ofFinite E; rw [← hE4, Nat.card_eq_fintype_card]; exact FiniteField.pow_card ω
  have hω0 : ω ≠ 0 := fun h0 ↦ hω (by rw [h0]; exact zero_mem _)
  have hω1 : ω ≠ 1 := fun h1 ↦ hω (by rw [h1]; exact one_mem _)
  have hω3 : ω ^ 3 = 1 := mul_right_cancel₀ hω0 (by rw [← pow_succ, hω4, one_mul])
  have hω_sq : ω ^ 2 + ω + 1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr hω1) (by linear_combination hω3)
  have hc_rel : (ω + 1) + star (ω + 1) + (ω + 1) * star (ω + 1) = 0 := by
    simp only [star_add, star_one, hω_star]; linear_combination hω3 + (ω ^ 2 + ω + 2) * hchar2E
  let R := hermitianReflection (oddUnitaryForm_isSymm E L hn) hv₀_unit hc_rel
  let x₀ : L := (R⁻¹).1 1
  have hx₀_eq : x₀ = algebraMap E L (ω ^ 2) + algebraMap E L ω * β₀ := by
    have hsc : star (ω + 1) = ω := by
      simp only [star_add, star_one, hω_star]; linear_combination hω_sq - ω * hchar2E
    change 1 + (star (ω + 1) * oddUnitaryForm E L hn 1 (1 + β₀)) • (1 + β₀) = _
    rw [h1v₀, mul_one, hsc, Algebra.smul_def, mul_add, mul_one, ← add_assoc,
      ← map_one (algebraMap E L), ← map_add]
    congr 2; linear_combination hω_sq - ω ^ 2 * hchar2E
  have hx₀9 : x₀ ^ 9 = 1 + β₀ + β₀ ^ 2 := by
    have hwL3 : (algebraMap E L ω) ^ 3 = 1 := by rw [← map_pow, hω3, map_one]
    have hwL_sq : (algebraMap E L ω) ^ 2 + algebraMap E L ω + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one (algebraMap E L), ← map_add, hω_sq, map_zero]
    rw [show (9 : ℕ) = 1 + 8 by rfl, pow_add, pow_one, hx₀_eq, h8, mul_pow, map_pow,
      show ((algebraMap E L ω) ^ 2) ^ 8 = ((algebraMap E L ω) ^ 3) ^ 5 * algebraMap E L ω by ring,
      show (algebraMap E L ω) ^ 8 = ((algebraMap E L ω) ^ 3) ^ 2 * (algebraMap E L ω) ^ 2 by ring,
      hwL3, one_pow, one_pow, one_mul, one_mul, hβ₀_fix]
    linear_combination (1 + β₀ ^ 2 + β₀ * algebraMap E L ω) * hwL3 + β₀ * hwL_sq - β₀ * hchar2L
  have hRx : R.1 x₀ = 1 := by change (R * R⁻¹).1 1 = 1; rw [mul_inv_cancel]; rfl
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := L) (by rw [← hRx, h0, map_zero])
  refine ⟨R, fun ⟨h', hh', hconj⟩ ↦ ?_⟩
  obtain ⟨⟨b, k⟩, rfl, _⟩ := oddUnitarySingerNormalizer_existsUnique_rep E L hn hh'
  have hfix : (b.1 : L) * x₀ ^ (2 ^ (2 * k.1)) = x₀ := by
    have h1 : oddUnitarySingerHom E L hn b * oddUnitaryFrob E L hn ^ k.1 =
        R⁻¹ * oddUnitaryFrob E L hn * R := by
      rw [mul_assoc]; exact eq_inv_mul_of_mul_eq (eq_mul_of_mul_inv_eq hconj)
    have h2 : (oddUnitarySingerHom E L hn b * oddUnitaryFrob E L hn ^ k.1).1 x₀ = x₀ := by
      rw [h1, Subgroup.coe_mul, Subgroup.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp, hRx,
        oddUnitaryFrob_apply, one_pow]
    simpa only [Subgroup.coe_mul, mul_apply_eq_comp, oddUnitarySingerHom_apply, Subgroup.coe_pow,
      oddUnitaryFrob_pow_apply, hq2] using h2
  have hb9 : (b.1 : L) ^ 9 = 1 := by
    have h := (mem_oddUnitarySingerUnit_iff E L).mp b.2; rw [hq2, hn3] at h; exact h
  have hx63 : x₀ ^ 63 = 1 := mul_right_cancel₀ hx₀_ne <| by
    have h := pow_q_pow_two_mul_finrank (E := E) x₀; rw [hq2, hn3] at h
    rw [← pow_succ, one_mul]; exact h
  have hx9_15 : (x₀ ^ 9) ^ 15 = 1 := by
    have hk_lt : k.1 < 3 := hn3 ▸ k.2
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with hk0 | hk1 | hk2
    · rw [hk0] at hfix; norm_num at hfix
      have hb1 : b = 1 := Subtype.ext (Units.ext (mul_right_cancel₀ hx₀_ne (by simpa using hfix)))
      have hc : R * (oddUnitarySingerHom E L hn b * oddUnitaryFrob E L hn ^ k.1) * R⁻¹ =
          oddUnitaryFrob E L hn := hconj
      rw [hb1, hk0, map_one, pow_zero, mul_one, mul_one, mul_inv_cancel] at hc
      have := orderOf_oddUnitaryFrob E L hn; rw [← hc, orderOf_one, hn3] at this; omega
    · rw [hk1] at hfix; norm_num at hfix
      have h9 := congrArg (· ^ 9) (mul_right_cancel₀ hx₀_ne (by
        rw [mul_assoc, ← pow_succ, hfix, one_mul] : (b.1 : L) * x₀ ^ 3 * x₀ = 1 * x₀))
      rw [mul_pow, hb9, one_mul, one_pow, ← pow_mul, show 3 * 9 = 9 * 3 by rfl, pow_mul] at h9
      rw [show (15 : ℕ) = 3 * 5 by rfl, pow_mul, h9, one_pow]
    · rw [hk2] at hfix; norm_num at hfix
      have h9 := congrArg (· ^ 9) (mul_right_cancel₀ hx₀_ne (by
        rw [mul_assoc, ← pow_succ, hfix, one_mul] : (b.1 : L) * x₀ ^ 15 * x₀ = 1 * x₀))
      rw [mul_pow, hb9, one_mul, one_pow, ← pow_mul, show 15 * 9 = 9 * 15 by rfl, pow_mul] at h9
      exact h9
  have hx9_eq1 : x₀ ^ 9 = 1 := by
    rw [show (15 : ℕ) = 7 * 2 + 1 by rfl, pow_add, pow_mul,
      show (x₀ ^ 9) ^ 7 = 1 by rw [← pow_mul]; exact hx63, one_pow, one_mul, pow_one] at hx9_15
    exact hx9_15
  have hβ1 : β₀ = 1 := mul_left_cancel₀ hβ₀_ne
    (by linear_combination hx₀9.symm.trans hx9_eq1 - β₀ * hchar2L)
  exact one_ne_zero (α := E) (by rw [← htr1, ← hβ1, htr₀])

omit [Finite L] in
private lemma odd_three_pow_rel {q : ℕ} (hq : 2 ≤ q) {β x₀ : L} (hx₀ : x₀ ≠ 0)
    (hr : (x₀ ^ (q ^ 2) - x₀) * β ^ (q ^ 2) = x₀) :
    x₀ ^ (q ^ 2 - 1) * β ^ (q ^ 2) = β ^ (q ^ 2) + 1 := by
  have hsub : x₀ * ((x₀ ^ (q ^ 2 - 1) - 1) * β ^ (q ^ 2)) = x₀ * 1 := by
    rw [← mul_assoc, mul_sub, ← pow_succ', Nat.sub_add_cancel (by nlinarith), mul_one]; exact hr
  linear_combination mul_left_cancel₀ hx₀ hsub

private lemma odd_three_two_conj_of (hn : Odd (Module.finrank E L)) (hn3 : Module.finrank E L = 3)
    {u : Lˣ} (hu : oddUnitaryForm E L hn (u : L) (u : L) = 0) {c : E} (hc : c + star c = 0)
    (hβ_prim : ∀ j : ℕ, 0 < j → j < Module.finrank E L →
      (algebraMap E L c * ((u : L) * (u : L) ^
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L))) ^
        (Nat.card E ^ j) ≠
      algebraMap E L c * ((u : L) * (u : L) ^
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L)))
    (g₂ : hermitianUnitarySubgroup (oddUnitaryForm E L hn))
    (hkill : ∀ {x : hermitianUnitarySubgroup (oddUnitaryForm E L hn)}
        {a : oddUnitarySingerUnit E L},
      x ∈ oddUnitarySingerNormalizer E L hn →
      x ∈ (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom →
      x ∉ Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) →
      x = oddUnitarySingerHom E L hn a * oddUnitaryFrob E L hn ^ 1 →
      let q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
      (((a.1 : L) * (u : L) ^ (q ^ 2 - 1)) ^ (q ^ 2) - (a.1 : L) * (u : L) ^ (q ^ 2 - 1)) *
        (algebraMap E L c * ((u : L) * (u : L) ^ (q ^ Module.finrank E L))) ^ (q ^ 2) =
        (a.1 : L) * (u : L) ^ (q ^ 2 - 1) → False) :
    let T₁ := hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu hc
    oddUnitarySingerNormalizer E L hn ⊓
      (oddUnitarySingerNormalizer E L hn).map (MulAut.conj T₁).toMonoidHom ⊓
      (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom =
        Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  let T₁ := hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu hc
  refine le_antisymm ?_ (le_inf (le_inf (center_le_oddUnitarySingerNormalizer hn)
    (center_le_map_conj (center_le_oddUnitarySingerNormalizer hn) T₁))
    (center_le_map_conj (center_le_oddUnitarySingerNormalizer hn) g₂))
  rintro h ⟨⟨hh, hhT₁⟩, hhg₂⟩; by_contra hnotZ
  rcases odd_three_inf_transvection_rep hn hn3 hu hc hβ_prim hh hhT₁ hnotZ with
    ⟨_, heq, hrel⟩ | ⟨_, heq, hrel⟩
  · exact hkill hh hhg₂ hnotZ heq hrel
  · exact hkill ((oddUnitarySingerNormalizer E L hn).inv_mem hh) (Subgroup.inv_mem _ hhg₂)
      (fun hz ↦ hnotZ (inv_inv h ▸ Subgroup.inv_mem _ hz)) heq hrel

private lemma odd_three_q_two_branch (hn : Odd (Module.finrank E L)) (hn3 : Module.finrank E L = 3)
    (hq2 : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2) :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitarySingerNormalizer E L hn ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₁).toMonoidHom ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  obtain ⟨u, β₀, hu_eq, hβ₀_fix, htr₀, hβ₀_ne, hβ₀_prim⟩ :=
    odd_exists_isotropic_lift (E := E) (L := L) hn (by omega)
  obtain ⟨c, hc0, hc⟩ := exists_add_star_eq_zero_ne_zero (E := E)
  have hu_iso : oddUnitaryForm E L hn (u : L) (u : L) = 0 := by
    rw [oddUnitaryForm_apply, hu_eq, htr₀]
  have hβ_prim := odd_prim_mul_algebraMap hc0 hβ₀_prim; rw [← hu_eq] at hβ_prim
  have hβ₀_fix8 : β₀ ^ 8 = β₀ := by rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← hq2, ← hn3]; exact hβ₀_fix
  have hE4 : Nat.card E = 4 := by
    rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)]
    change q ^ 2 = 4; rw [hq2]; rfl
  have hchar2E : (2 : E) = 0 := by
    obtain ⟨p, _⟩ := CharP.exists E; have hp := CharP.char_is_prime E p
    have : Fact p.Prime := ⟨hp⟩; let _ := Fintype.ofFinite E
    obtain ⟨n₀, _, hcard⟩ := FiniteField.card E p
    have h2dvd : 2 ∣ p ^ (n₀ : ℕ) := by rw [← hcard, ← Nat.card_eq_fintype_card, hE4]; decide
    have : CharP E 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)) ▸ inferInstance
    simpa using CharP.cast_eq_zero E 2
  have hchar2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap E L) 2, hchar2E, map_zero]
  have hβ₀_tr_sum : β₀ + β₀ ^ 2 + β₀ ^ 4 = 0 := by
    have h := congrArg (algebraMap E L) htr₀
    rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hn3, hE4] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    rw [show β₀ ^ (4 ^ 2) = (β₀ ^ 8) ^ 2 by ring, hβ₀_fix8] at h; linear_combination h
  obtain ⟨g₂, hg₂⟩ :=
    odd_three_q_two_exists_conj hn hn3 hq2 hE4 hchar2E hchar2L hβ₀_fix8 htr₀ hβ₀_tr_sum hβ₀_ne
  have hc_eq1 : c = 1 := by
    have hmemK : c ∈ (starRingEnd E).eqLocusField (RingHom.id E) :=
      RingHom.mem_eqLocusField.mpr (by rw [starRingEnd_apply]; linear_combination hc - c * hchar2E)
    let _ := Fintype.ofFinite ((starRingEnd E).eqLocusField (RingHom.id E))
    have h1 : (⟨c, hmemK⟩ : (starRingEnd E).eqLocusField (RingHom.id E)) ^ 2 = ⟨c, hmemK⟩ := by
      rw [← hq2]; change _ ^ Nat.card _ = _
      rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
    exact mul_left_cancel₀ hc0 (by simpa [sq] using congrArg Subtype.val h1)
  have hβ₀_pow7 : β₀ ^ 7 = 1 :=
    mul_right_cancel₀ hβ₀_ne (by rw [← pow_succ, one_mul]; exact hβ₀_fix8)
  refine ⟨hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu_iso hc, g₂,
    odd_three_two_conj_of hn hn3 hu_iso hc hβ_prim g₂ fun {x a} _ hxg₂ _ hx hrel ↦ ?_⟩
  have h1 := odd_three_pow_rel (by omega : 2 ≤ q)
    (mul_ne_zero a.1.ne_zero (pow_ne_zero _ u.ne_zero)) hrel
  rw [show algebraMap E L c * ((u : L) * (u : L) ^ (q ^ Module.finrank E L)) = β₀ by
    rw [hc_eq1, map_one, one_mul]; exact hu_eq,
    show Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2 from hq2, hq2] at h1
  norm_num at h1
  have hβ54 : (β₀ - 1) * β₀ ^ 4 = 1 := by
    have h3 : 1 + β₀ + β₀ ^ 3 = 0 := mul_left_cancel₀ hβ₀_ne (by linear_combination hβ₀_tr_sum)
    linear_combination β₀ ^ 4 * h3 - hβ₀_pow7 - (β₀ ^ 4 + 1) * hchar2L
  have hau3 : ((a.1 : L) * (u : L) ^ 3) ^ 3 = β₀ := mul_right_cancel₀ (pow_ne_zero 4 hβ₀_ne)
    (by linear_combination h1 - hβ54)
  rw [mul_pow, ← pow_mul, show (u : L) ^ (3 * 3) = β₀ by
    rw [show (3 * 3 : ℕ) = 1 + 2 ^ 3 by rfl, pow_add, pow_one, ← hq2, ← hn3]
    exact hu_eq] at hau3
  obtain ⟨d, hd⟩ := exists_unitary_of_pow_q_add_one (E := E) (x := (a.1 : L)) (by
    change (a.1 : L) ^ (q + 1) = 1; rw [hq2]
    exact mul_right_cancel₀ hβ₀_ne (hau3.trans (one_mul β₀).symm))
  have hza : oddUnitarySingerHom E L hn a ∈
      Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
    rw [← hermitianScalarSubgroup_eq_center (oddUnitaryForm_isSymm E L hn)
      (oddUnitaryForm_separatingLeft E L hn)]
    exact ⟨d, Subtype.ext (LinearEquiv.ext fun v ↦ by simp [Algebra.smul_def, hd])⟩
  exact hg₂ (by
    rw [show oddUnitaryFrob E L hn = (oddUnitarySingerHom E L hn a)⁻¹ * x by
      rw [hx, pow_one]; group]
    exact Subgroup.mul_mem _
      (center_le_map_conj (center_le_oddUnitarySingerNormalizer hn) g₂ (Subgroup.inv_mem _ hza))
      hxg₂)

private lemma odd_three_q_ge_three_branch (hn : Odd (Module.finrank E L))
    (hn3 : Module.finrank E L = 3)
    (hq3 : 3 ≤ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))) :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitarySingerNormalizer E L hn ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₁).toMonoidHom ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  obtain ⟨u, β₀, hu_eq, _, htr₀, hβ₀_ne, hβ₀_prim⟩ :=
    odd_exists_isotropic_lift (E := E) (L := L) hn (by omega)
  obtain ⟨c, hc0, hc⟩ := exists_add_star_eq_zero_ne_zero (E := E)
  have hu_iso : oddUnitaryForm E L hn (u : L) (u : L) = 0 := by
    rw [oddUnitaryForm_apply, hu_eq, htr₀]
  have hβ_prim := odd_prim_mul_algebraMap hc0 hβ₀_prim; rw [← hu_eq] at hβ_prim
  set β : L := algebraMap E L c * ((u : L) * (u : L) ^ (q ^ Module.finrank E L))
  have hβ_ne : β ^ (q ^ 2) ≠ 0 := pow_ne_zero _ <|
    mul_ne_zero ((map_ne_zero (algebraMap E L)).mpr hc0) (by rw [hu_eq]; exact hβ₀_ne)
  let T₁ := hermitianTransvection (oddUnitaryForm_isSymm E L hn) hu_iso hc
  obtain ⟨ζ, hζ_gen⟩ := IsCyclic.exists_generator (α := oddUnitarySingerUnit E L)
  let s := oddUnitarySingerHom E L hn ζ; let g₂ := s * T₁ * s⁻¹
  have hs_mem : s ∈ oddUnitarySingerNormalizer E L hn := by
    rw [oddUnitarySingerNormalizer_def]; exact Subgroup.mem_sup_left ⟨ζ, rfl⟩
  refine ⟨T₁, g₂, odd_three_two_conj_of hn hn3 hu_iso hc hβ_prim g₂
    fun {x a} hx hxg₂ hx_notZ hx_eq hrel ↦ ?_⟩
  let y := s⁻¹ * x * s
  have hyH : y ∈ oddUnitarySingerNormalizer E L hn :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hs_mem) hx) hs_mem
  have hyT₁ : y ∈ (oddUnitarySingerNormalizer E L hn).map (MulAut.conj T₁).toMonoidHom := by
    obtain ⟨h', hh', hconj⟩ := hxg₂
    refine ⟨s⁻¹ * h' * s, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hs_mem) hh')
      hs_mem, ?_⟩
    change T₁ * (s⁻¹ * h' * s) * T₁⁻¹ = s⁻¹ * x * s
    have hc' : s * T₁ * s⁻¹ * h' * (s * T₁ * s⁻¹)⁻¹ = x := hconj
    rw [← hc']; group
  have hy_notZ : y ∉ Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) :=
    fun hyZ ↦ hx_notZ (by
      rw [show x = s * y * s⁻¹ by simp only [y]; group, Subgroup.mem_center_iff.mp hyZ s]
      simpa using hyZ)
  let a₂ : oddUnitarySingerUnit E L := ζ⁻¹ * a * ζ ^ (q ^ 2)
  have hy_eq : y = oddUnitarySingerHom E L hn a₂ * oddUnitaryFrob E L hn ^ 1 := by
    have hfrob := oddUnitaryFrob_conj_singer E L hn ζ
    calc s⁻¹ * x * s = (oddUnitarySingerHom E L hn ζ)⁻¹ * oddUnitarySingerHom E L hn a *
          (oddUnitaryFrob E L hn * oddUnitarySingerHom E L hn ζ * (oddUnitaryFrob E L hn)⁻¹) *
            oddUnitaryFrob E L hn ^ 1 := by simp only [s, hx_eq, pow_one]; group
      _ = oddUnitarySingerHom E L hn a₂ * oddUnitaryFrob E L hn ^ 1 := by
          rw [hfrob]; simp only [a₂, map_mul, map_inv]; rfl
  have hrel' : (((a₂.1 : L) * (u : L) ^ (q ^ 2 - 1)) ^ (q ^ 2) -
      (a₂.1 : L) * (u : L) ^ (q ^ 2 - 1)) * β ^ (q ^ 2) = (a₂.1 : L) * (u : L) ^ (q ^ 2 - 1) := by
    rcases odd_three_inf_transvection_rep hn hn3 hu_iso hc hβ_prim hyH hyT₁ hy_notZ with
        ⟨a', ha', hrela'⟩ | ⟨a', ha', _⟩
    · have heq : a₂ = a' := congrArg Prod.fst <|
        (oddUnitarySingerNormalizer_existsUnique_rep E L hn hyH).unique
          (y₁ := (a₂, ⟨1, by omega⟩)) (y₂ := (a', ⟨1, by omega⟩)) hy_eq.symm ha'.symm
      exact heq.symm ▸ hrela'
    · exfalso
      have h1 : oddUnitarySingerHom E L hn (a₂ * a' ^ (q ^ 2)) *
          oddUnitaryFrob E L hn ^ 2 = 1 := by
        calc oddUnitarySingerHom E L hn (a₂ * a' ^ (q ^ 2)) * oddUnitaryFrob E L hn ^ 2 =
            (oddUnitarySingerHom E L hn a₂ * oddUnitaryFrob E L hn) *
              (oddUnitarySingerHom E L hn a' * oddUnitaryFrob E L hn) := by
                rw [map_mul, ← oddUnitaryFrob_conj_singer E L hn a']; simp only [sq]; group
          _ = y * y⁻¹ := by rw [← pow_one (oddUnitaryFrob E L hn), ← hy_eq, ← ha']
          _ = 1 := mul_inv_cancel y
      have hu := (oddUnitarySingerNormalizer_existsUnique_rep E L hn
        (oddUnitarySingerNormalizer E L hn).one_mem).unique
        (y₁ := (_, ⟨2, by omega⟩)) (y₂ := (1, ⟨0, by omega⟩)) h1 (by simp)
      have h20 : (2 : ℕ) = 0 := congrArg (fun p ↦ p.2.1) hu; omega
  have hsame := mul_right_cancel₀ hβ_ne <|
    (odd_three_pow_rel (by omega) (mul_ne_zero a₂.1.ne_zero (pow_ne_zero _ u.ne_zero)) hrel').trans
      (odd_three_pow_rel (by omega) (mul_ne_zero a.1.ne_zero (pow_ne_zero _ u.ne_zero)) hrel).symm
  rw [mul_pow, mul_pow] at hsame
  have haeq := mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ u.ne_zero)) hsame
  have ha₂_div : a₂ * a⁻¹ = ζ ^ (q ^ 2 - 1) := mul_left_cancel (a := ζ) <| by
    simp only [a₂]; rw [← pow_succ', Nat.sub_add_cancel (by nlinarith), ← mul_assoc, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel, one_mul, mul_comm a (ζ ^ (q ^ 2)), mul_assoc, mul_inv_cancel,
      mul_one]
  have hw1 : ((ζ ^ (q ^ 2 - 1)).1 : L) ^ (q ^ 2 - 1) = 1 := by
    rw [← ha₂_div]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_pow, inv_pow, haeq]
    exact mul_inv_cancel₀ (pow_ne_zero _ a.1.ne_zero)
  have hw3 : ((ζ ^ (q ^ 2 - 1)).1 : L) ^ (q ^ 3 + 1) = 1 := by
    have h := (mem_oddUnitarySingerUnit_iff E L).mp (ζ ^ (q ^ 2 - 1)).2; rw [hn3] at h; exact h
  rw [show q ^ 3 + 1 = (q ^ 2 - 1) * q + (q + 1) by zify [show 1 ≤ q ^ 2 by nlinarith]; ring,
    pow_add, pow_mul, hw1, one_pow, one_mul] at hw3
  have hdvd : q ^ 3 + 1 ∣ (q ^ 2 - 1) * (q + 1) := by
    rw [← show orderOf ζ = q ^ 3 + 1 by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ_gen, natCard_oddUnitarySingerUnit, hn3]]
    exact orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (Units.ext <| by
      simpa only [pow_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
        Units.val_one] using hw3))
  rw [show q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) by zify [show q ≤ q ^ 2 by nlinarith]; ring,
    mul_comm (q ^ 2 - 1)] at hdvd
  have hdvd' := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q + 1) hdvd
  have hle := Nat.le_of_dvd (by omega : 0 < q - 2) ((Nat.dvd_add_right dvd_rfl).mp
    ((show q ^ 2 - 1 = (q ^ 2 - q + 1) + (q - 2) by
      zify [show 1 ≤ q ^ 2 by nlinarith, show q ≤ q ^ 2 by nlinarith, show 2 ≤ q by omega]
      ring) ▸ hdvd'))
  zify [show q ≤ q ^ 2 by nlinarith, show 2 ≤ q by omega] at hle; nlinarith

variable (E L)

/-- Two-conjugate theorem for `[L : E] = 3`. -/
theorem exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center_of_eq_three
    (hn : Odd (Module.finrank E L)) (hn3 : Module.finrank E L = 3) :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitarySingerNormalizer E L hn ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₁).toMonoidHom ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  have hq : 2 ≤ Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  by_cases hq2 : Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) = 2
  · exact odd_three_q_two_branch hn hn3 hq2
  · exact odd_three_q_ge_three_branch hn hn3 (by omega)

/-- Unified two-conjugate theorem for every odd `[L : E]`. -/
theorem exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center
    (hn : Odd (Module.finrank E L)) :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (oddUnitaryForm E L hn),
      oddUnitarySingerNormalizer E L hn ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₁).toMonoidHom ⊓
        (oddUnitarySingerNormalizer E L hn).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (oddUnitaryForm E L hn)) := by
  by_cases hn5 : 5 ≤ Module.finrank E L
  · exact two_conj_of_one_conj (center_le_oddUnitarySingerNormalizer hn)
      (exists_conj_inf_oddUnitarySingerNormalizer_eq_center_of_five_le E L hn hn5)
  · have ⟨k, hk⟩ := hn
    rcases (by omega : Module.finrank E L = 1 ∨ Module.finrank E L = 3) with hn1 | hn3
    · refine two_conj_of_one_conj (center_le_oddUnitarySingerNormalizer hn)
        ⟨1, le_antisymm ?_ (le_inf (center_le_oddUnitarySingerNormalizer hn)
          (center_le_map_conj (center_le_oddUnitarySingerNormalizer hn) 1))⟩
      intro h _
      have hpow1 (x : L) : x ^ Nat.card E = x := by
        simpa [hn1] using DFunLike.congr_fun (frobeniusLinearEquiv_pow_finrank E L) x
      obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_card_eq_self (h.1 1) (hpow1 (h.1 1))
      have hc0 : c ≠ 0 := fun h0 ↦ (map_ne_zero_iff h.1 h.1.injective).mpr one_ne_zero
        (by rw [← hc, h0, map_zero])
      refine oddUnitary_mem_center_of_mem_scalar hn ⟨Units.mk0 c hc0, LinearEquiv.ext fun v ↦ ?_⟩
      obtain ⟨r, hr⟩ := mem_range_algebraMap_of_pow_card_eq_self v (hpow1 v)
      rw [← hr, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, scalarLinearEquiv_apply,
        Units.val_mk0, ← Algebra.algebraMap_eq_smul_one, hc]
    · exact exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center_of_eq_three E L hn hn3
end OddUnitaryBaseSize

/-! ### 3. `Subgroup.baseSize` Corollaries and Matrix Transport -/

section OddBaseSizeAndMatrixTransport

private lemma baseSize_le_two_of_conj_inf_eq_center {G : Type*} [Group G] {H : Subgroup G}
    (hZ : Subgroup.center G ≤ H) {g : G}
    (hg : H ⊓ H.map (MulAut.conj g).toMonoidHom = Subgroup.center G) :
    PaperLib.Subgroup.baseSize H ≤ 2 :=
  PaperLib.Subgroup.baseSize_le_of_iInf_conj_le_normalCore H ![1, g] <| (le_inf
    (by simpa [MulAut.one_def, Subgroup.map_id] using
      iInf_le (fun i : Fin 2 ↦ H.map (MulAut.conj (![1, g] i)).toMonoidHom) 0)
    (by simpa using iInf_le (fun i : Fin 2 ↦ H.map (MulAut.conj (![1, g] i)).toMonoidHom) 1)).trans
    (hg.le.trans (Subgroup.normal_le_normalCore.mpr hZ))

private lemma baseSize_le_three_of_two_conj_inf_eq_center {G : Type*} [Group G] {H : Subgroup G}
    (hZ : Subgroup.center G ≤ H) {g₁ g₂ : G}
    (hg : H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓ H.map (MulAut.conj g₂).toMonoidHom =
      Subgroup.center G) : PaperLib.Subgroup.baseSize H ≤ 3 :=
  PaperLib.Subgroup.baseSize_le_of_iInf_conj_le_normalCore H ![1, g₁, g₂] <| (le_inf (le_inf
    (by simpa [MulAut.one_def, Subgroup.map_id] using
      iInf_le (fun i : Fin 3 ↦ H.map (MulAut.conj (![1, g₁, g₂] i)).toMonoidHom) 0)
    (by simpa using
      iInf_le (fun i : Fin 3 ↦ H.map (MulAut.conj (![1, g₁, g₂] i)).toMonoidHom) 1))
    (by simpa using
      iInf_le (fun i : Fin 3 ↦ H.map (MulAut.conj (![1, g₁, g₂] i)).toMonoidHom) 2)).trans
    (hg.le.trans (Subgroup.normal_le_normalCore.mpr hZ))

private lemma map_conj_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (H : Subgroup G₁) (g : G₁) :
    (H.map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom =
      (H.map (MulAut.conj g).toMonoidHom).map e.toMonoidHom := by
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨_, ⟨h, hh, rfl⟩, hy⟩ ↦ ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, by simpa using hy⟩,
    fun ⟨_, ⟨h, hh, rfl⟩, hy⟩ ↦ ⟨e h, ⟨h, hh, rfl⟩, by simpa using hy⟩⟩

private lemma map_center_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (Subgroup.center G₁).map e.toMonoidHom = Subgroup.center G₂ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, e.injective.eq_iff, exists_eq_right,
    Subgroup.mem_center_iff]
  exact ⟨fun hx z ↦ by obtain ⟨w, rfl⟩ := e.surjective z; rw [← map_mul, ← map_mul, hx w],
    fun hx w ↦ e.injective (by rw [map_mul, map_mul, hx (e w)])⟩

private lemma exists_conj_inf_map_eq_center {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {H : Subgroup G₁} (hex : ∃ g : G₁, H ⊓ H.map (MulAut.conj g).toMonoidHom = Subgroup.center G₁) :
    ∃ g : G₂, H.map e.toMonoidHom ⊓ (H.map e.toMonoidHom).map (MulAut.conj g).toMonoidHom =
      Subgroup.center G₂ :=
  let ⟨g₀, hg₀⟩ := hex
  ⟨e g₀, by rw [map_conj_mulEquiv e _ g₀, ← Subgroup.map_inf _ _ _ e.injective, hg₀,
    map_center_mulEquiv e]⟩

private lemma exists_two_conj_inf_map_eq_center {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁}
    (hex : ∃ g₁ g₂ : G₁, H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓
      H.map (MulAut.conj g₂).toMonoidHom = Subgroup.center G₁) :
    ∃ g₁ g₂ : G₂, H.map e.toMonoidHom ⊓ (H.map e.toMonoidHom).map (MulAut.conj g₁).toMonoidHom ⊓
      (H.map e.toMonoidHom).map (MulAut.conj g₂).toMonoidHom = Subgroup.center G₂ :=
  let ⟨g₁, g₂, hg⟩ := hex
  ⟨e g₁, e g₂, by rw [map_conj_mulEquiv e _ g₁, map_conj_mulEquiv e _ g₂,
    ← Subgroup.map_inf _ _ _ e.injective, ← Subgroup.map_inf _ _ _ e.injective, hg,
    map_center_mulEquiv e]⟩

variable (E L : Type*) [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [Field L] [Finite L] [Algebra E L]

/-- Base-size bound `b_H(GU_n(q)) ≤ 2` for odd-degree unitary Singer normalizers with `n ≥ 5`. -/
theorem baseSize_oddUnitarySingerNormalizer_le_two (hn : Odd (Module.finrank E L))
    (hn5 : 5 ≤ Module.finrank E L) :
    PaperLib.Subgroup.baseSize (oddUnitarySingerNormalizer E L hn) ≤ 2 :=
  let ⟨_, hg⟩ := exists_conj_inf_oddUnitarySingerNormalizer_eq_center_of_five_le E L hn hn5
  baseSize_le_two_of_conj_inf_eq_center (center_le_oddUnitarySingerNormalizer hn) hg

/-- Base-size bound `b_H(GU_n(q)) ≤ 3` for every odd-degree unitary Singer normalizer. -/
theorem baseSize_oddUnitarySingerNormalizer_le_three (hn : Odd (Module.finrank E L)) :
    PaperLib.Subgroup.baseSize (oddUnitarySingerNormalizer E L hn) ≤ 3 :=
  let ⟨_, _, hg⟩ := exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center E L hn
  baseSize_le_three_of_two_conj_inf_eq_center (center_le_oddUnitarySingerNormalizer hn) hg

variable {E L}

/-- Matrix-group transport of the single-conjugate intersection theorem for odd `n ≥ 5`. -/
theorem exists_conj_inf_map_oddUnitarySingerNormalizer_eq_center_of_five_le
    {n : ℕ} (hn : Odd (Module.finrank E L)) (hn5 : 5 ≤ n) (b : Module.Basis (Fin n) E L)
    (hb : ∀ i j, oddUnitaryForm E L hn (b i) (b j) = if i = j then 1 else 0) :
    let H := (oddUnitarySingerNormalizer E L hn).map (hermitianUnitaryEquivMatrix b hb).toMonoidHom
    ∃ g : Matrix.unitaryGroup (Fin n) E,
      H ⊓ H.map (MulAut.conj g).toMonoidHom = Subgroup.center (Matrix.unitaryGroup (Fin n) E) :=
  exists_conj_inf_map_eq_center (hermitianUnitaryEquivMatrix b hb)
    (exists_conj_inf_oddUnitarySingerNormalizer_eq_center_of_five_le E L hn
      (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact hn5))

/-- Matrix-group transport of the unified two-conjugate intersection theorem for all odd `n`. -/
theorem exists_two_conj_inf_map_oddUnitarySingerNormalizer_eq_center
    {n : ℕ} (hn : Odd (Module.finrank E L)) (b : Module.Basis (Fin n) E L)
    (hb : ∀ i j, oddUnitaryForm E L hn (b i) (b j) = if i = j then 1 else 0) :
    let H := (oddUnitarySingerNormalizer E L hn).map (hermitianUnitaryEquivMatrix b hb).toMonoidHom
    ∃ g₁ g₂ : Matrix.unitaryGroup (Fin n) E,
      H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓ H.map (MulAut.conj g₂).toMonoidHom =
        Subgroup.center (Matrix.unitaryGroup (Fin n) E) :=
  exists_two_conj_inf_map_eq_center (hermitianUnitaryEquivMatrix b hb)
    (exists_two_conj_inf_oddUnitarySingerNormalizer_eq_center E L hn)

/-- Matrix-group base-size bound `≤ 2` for odd `n ≥ 5`. -/
theorem baseSize_map_oddUnitarySingerNormalizer_le_two
    {n : ℕ} (hn : Odd (Module.finrank E L)) (hn5 : 5 ≤ n) (b : Module.Basis (Fin n) E L)
    (hb : ∀ i j, oddUnitaryForm E L hn (b i) (b j) = if i = j then 1 else 0) :
    PaperLib.Subgroup.baseSize ((oddUnitarySingerNormalizer E L hn).map
      (hermitianUnitaryEquivMatrix b hb).toMonoidHom) ≤ 2 := by
  rw [PaperLib.Subgroup.baseSize_map_mulEquiv]
  exact baseSize_oddUnitarySingerNormalizer_le_two E L hn
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact hn5)

/-- Matrix-group base-size bound `≤ 3` for all odd `n`. -/
theorem baseSize_map_oddUnitarySingerNormalizer_le_three
    {n : ℕ} (hn : Odd (Module.finrank E L)) (b : Module.Basis (Fin n) E L)
    (hb : ∀ i j, oddUnitaryForm E L hn (b i) (b j) = if i = j then 1 else 0) :
    PaperLib.Subgroup.baseSize ((oddUnitarySingerNormalizer E L hn).map
      (hermitianUnitaryEquivMatrix b hb).toMonoidHom) ≤ 3 := by
  rw [PaperLib.Subgroup.baseSize_map_mulEquiv]
  exact baseSize_oddUnitarySingerNormalizer_le_three E L hn

end OddBaseSizeAndMatrixTransport
end SingerCycle
