module

public import PaperLib.GroupTheory.Perm.PermutationBase.Defs
public import PaperLib.GroupTheory.SingerCycle.UnitaryModels

/-!
# Small-Base Intersections and Base-Size Bounds for Even-Degree Unitary Singer Normalizers

Pure-proof under standard Lean axioms of exact small-base conjugate intersection theorems and
`Subgroup.baseSize` bounds
for even-degree (`2m = 2 [L : E]`) unitary Singer normalizers over finite fields with a quadratic
involution (`FiniteField.IsQuadraticInvolution (starRingEnd E)`), plus transport to
`Matrix.unitaryGroup`.

## Main declarations

- `SingerCycle.evenUnitaryUnipotent`, `SingerCycle.evenUnitaryUnipotent_def`,
  `SingerCycle.evenUnitaryUnipotent_apply`, `SingerCycle.evenUnitaryUnipotent_inv_apply`
- `SingerCycle.exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_one`,
  `SingerCycle.exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_two`,
  `SingerCycle.exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_three_le`,
  `SingerCycle.exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center`
- `SingerCycle.baseSize_evenUnitarySingerNormalizer_le_two_of_eq_one`,
  `SingerCycle.baseSize_evenUnitarySingerNormalizer_le_two`,
  `SingerCycle.baseSize_evenUnitarySingerNormalizer_le_three`
- Matrix-group transport corollaries:
  `SingerCycle.exists_conj_inf_map_evenUnitarySingerNormalizer_eq_center_of_three_le`,
  `SingerCycle.exists_two_conj_inf_map_evenUnitarySingerNormalizer_eq_center`,
  `SingerCycle.baseSize_map_evenUnitarySingerNormalizer_le_two`,
  `SingerCycle.baseSize_map_evenUnitarySingerNormalizer_le_three`.
-/

@[expose] public section

namespace SingerCycle

/-! ### 1. Hyperbolic Unipotent Unitary Operators -/

section EvenUnipotent
variable {E L : Type*} [Field E] [StarRing E] [Field L] [Algebra E L]

/-- Hyperbolic unipotent unitary operator `(u₁, u₂) ↦ (u₁ + S u₂, u₂)` for skew-adjoint `S`. -/
noncomputable def evenUnitaryUnipotent (S : ConjSpace E L →ₗ[E] L)
    (hS : ∀ u₂ v₂ : ConjSpace E L,
      Algebra.trace E L (S u₂ * (ConjSpace.toConj E L).symm v₂) +
        star (Algebra.trace E L (S v₂ * (ConjSpace.toConj E L).symm u₂)) = 0) :
    hermitianUnitarySubgroup (evenUnitaryForm E L) :=
  ⟨{ toFun := fun u ↦ (u.1 + S u.2, u.2), invFun := fun u ↦ (u.1 - S u.2, u.2)
     left_inv := fun ⟨_, _⟩ ↦ Prod.ext (add_sub_cancel_right _ _) rfl
     right_inv := fun ⟨_, _⟩ ↦ Prod.ext (sub_add_cancel _ _) rfl
     map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (by simp [map_add]; abel) rfl
     map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext (by simp [map_smul]) rfl },
    fun ⟨_, u₂⟩ ⟨_, v₂⟩ ↦ by
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evenUnitaryForm_apply,
        add_mul, map_add, star_add]; linear_combination hS u₂ v₂⟩

/-- Definitional underlying function of `SingerCycle.evenUnitaryUnipotent`. -/
lemma evenUnitaryUnipotent_def (S : ConjSpace E L →ₗ[E] L)
    (hS : ∀ u₂ v₂ : ConjSpace E L,
      Algebra.trace E L (S u₂ * (ConjSpace.toConj E L).symm v₂) +
        star (Algebra.trace E L (S v₂ * (ConjSpace.toConj E L).symm u₂)) = 0) :
    ((evenUnitaryUnipotent S hS).1 : L × ConjSpace E L → L × ConjSpace E L) =
      fun u ↦ (u.1 + S u.2, u.2) := rfl

@[simp, grind =]
theorem evenUnitaryUnipotent_apply (S : ConjSpace E L →ₗ[E] L)
    (hS : ∀ u₂ v₂ : ConjSpace E L,
      Algebra.trace E L (S u₂ * (ConjSpace.toConj E L).symm v₂) +
        star (Algebra.trace E L (S v₂ * (ConjSpace.toConj E L).symm u₂)) = 0)
    (u : L × ConjSpace E L) : (evenUnitaryUnipotent S hS).1 u = (u.1 + S u.2, u.2) := rfl

@[grind =]
theorem evenUnitaryUnipotent_inv_apply (S : ConjSpace E L →ₗ[E] L)
    (hS : ∀ u₂ v₂ : ConjSpace E L,
      Algebra.trace E L (S u₂ * (ConjSpace.toConj E L).symm v₂) +
        star (Algebra.trace E L (S v₂ * (ConjSpace.toConj E L).symm u₂)) = 0)
    (u : L × ConjSpace E L) : ((evenUnitaryUnipotent S hS)⁻¹).1 u = (u.1 - S u.2, u.2) := rfl

private lemma skew_add {S₁ S₂ : ConjSpace E L →ₗ[E] L}
    (h₁ : ∀ u₂ v₂, Algebra.trace E L (S₁ u₂ * (ConjSpace.toConj E L).symm v₂) +
      star (Algebra.trace E L (S₁ v₂ * (ConjSpace.toConj E L).symm u₂)) = 0)
    (h₂ : ∀ u₂ v₂, Algebra.trace E L (S₂ u₂ * (ConjSpace.toConj E L).symm v₂) +
      star (Algebra.trace E L (S₂ v₂ * (ConjSpace.toConj E L).symm u₂)) = 0)
    (u₂ v₂ : ConjSpace E L) :
    Algebra.trace E L ((S₁ + S₂) u₂ * (ConjSpace.toConj E L).symm v₂) +
      star (Algebra.trace E L ((S₁ + S₂) v₂ * (ConjSpace.toConj E L).symm u₂)) = 0 := by
  simp only [LinearMap.add_apply, add_mul, map_add, star_add]
  linear_combination h₁ u₂ v₂ + h₂ u₂ v₂
end EvenUnipotent

/-! ### 2. Finite-Field Frobenius Helpers and Even-Degree Small-Base Theorems -/

section EvenUnitaryBaseSize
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

private lemma pow_q_pow_mod (k : ℕ) (x : L) :
    x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
      (k % (2 * Module.finrank E L))) =
      x ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ k) := by
  have hqpow (r : ℕ) (y : L) : (qFrobEquiv E L ^ (2 * Module.finrank E L * r)) y = y := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, pow_add, ringEquiv_mul_apply,
        (by rw [qFrobEquiv_pow_apply, pow_q_pow_two_mul_finrank] :
          (qFrobEquiv E L ^ (2 * Module.finrank E L)) y = y), ih]
  rw [← qFrobEquiv_pow_apply, ← qFrobEquiv_pow_apply]
  conv_rhs => rw [← Nat.div_add_mod k (2 * Module.finrank E L), pow_add, ringEquiv_mul_apply, hqpow]

private lemma qFrob_pow_odd_algebraMap {r : ℕ} (hr : Odd r) (c : E) :
    (qFrobEquiv E L ^ r) (algebraMap E L c) = algebraMap E L (star c) := by
  obtain ⟨k, rfl⟩ := hr; induction k with
  | zero => simpa using qFrobEquiv_algebraMap E L c
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ringEquiv_mul_apply, ih, sq,
      ringEquiv_mul_apply, qFrobEquiv_algebraMap, qFrobEquiv_algebraMap, star_star]

private lemma trace_qFrob_pow_odd {r : ℕ} (hr : Odd r) (x : L) :
    Algebra.trace E L ((qFrobEquiv E L ^ r) x) = star (Algebra.trace E L x) := by
  obtain ⟨k, rfl⟩ := hr; induction k generalizing x with
  | zero => simpa using trace_qFrobEquiv E L x
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add, ringEquiv_mul_apply, sq,
      ringEquiv_mul_apply, trace_qFrobEquiv, trace_qFrobEquiv, star_star, ih]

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

private noncomputable def oddFrobLinearMap {r : ℕ} (hr : Odd r) (c : L) :
    ConjSpace E L →ₗ[E] L where
  toFun u := c * ((ConjSpace.toConj E L).symm u) ^
    (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ r)
  map_add' _ _ := by simp only [map_add, ← qFrobEquiv_pow_apply E L r, mul_add]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, ConjSpace.symm_toConj_smul, ← qFrobEquiv_pow_apply E L r,
      Algebra.smul_def, map_mul, qFrob_pow_odd_algebraMap hr, star_star]; ring

private lemma oddFrobLinearMap_apply {r : ℕ} (hr : Odd r) (c w : L) :
    oddFrobLinearMap (E := E) hr c (ConjSpace.toConj E L w) =
      c * w ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ r) := by
  simp only [oddFrobLinearMap, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]

private noncomputable def skewFrobPair {r : ℕ} (hr : Odd r) (hrlt : r < 2 * Module.finrank E L)
    (c : L) : ConjSpace E L →ₗ[E] L :=
  oddFrobLinearMap hr c - oddFrobLinearMap (r := 2 * Module.finrank E L - r)
    (by obtain ⟨k, hk⟩ := hr; exact ⟨Module.finrank E L - k - 1, by omega⟩)
    (c ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * Module.finrank E L - r)))

private lemma skewFrobPair_apply {r : ℕ} (hr : Odd r) (hrlt : r < 2 * Module.finrank E L)
    (c w : L) :
    skewFrobPair (E := E) hr hrlt c (ConjSpace.toConj E L w) =
      c * w ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ r) -
        c ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
          (2 * Module.finrank E L - r)) * w ^ (Nat.card ((starRingEnd E).eqLocusField
            (RingHom.id E)) ^ (2 * Module.finrank E L - r)) := by
  simp only [skewFrobPair, LinearMap.sub_apply, oddFrobLinearMap_apply]

private lemma skewFrobPair_skew {r : ℕ} (hr : Odd r) (hrlt : r < 2 * Module.finrank E L) (c : L)
    (u₂ v₂ : ConjSpace E L) :
    Algebra.trace E L (skewFrobPair (E := E) hr hrlt c u₂ * (ConjSpace.toConj E L).symm v₂) +
      star (Algebra.trace E L
        (skewFrobPair (E := E) hr hrlt c v₂ * (ConjSpace.toConj E L).symm u₂)) = 0 := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)); set m := Module.finrank E L
  obtain ⟨w₁, rfl⟩ := (ConjSpace.toConj E L).surjective u₂
  obtain ⟨w₂, rfl⟩ := (ConjSpace.toConj E L).surjective v₂
  have hodd' : Odd (2 * m - r) := by obtain ⟨k, hk⟩ := hr; exact ⟨m - k - 1, by omega⟩
  simp only [skewFrobPair_apply, AddEquiv.symm_apply_apply, sub_mul, map_sub, star_sub]
  have h1 : star (Algebra.trace E L (c * w₂ ^ (q ^ r) * w₁)) =
      Algebra.trace E L (c ^ (q ^ (2 * m - r)) * w₁ ^ (q ^ (2 * m - r)) * w₂) := by
    rw [← trace_qFrob_pow_odd hodd', qFrobEquiv_pow_apply, mul_pow, mul_pow, ← pow_mul, ← pow_add,
      Nat.add_sub_of_le hrlt.le, pow_q_pow_two_mul_finrank]; congr 1; ring
  have h2 : star (Algebra.trace E L (c ^ (q ^ (2 * m - r)) * w₂ ^ (q ^ (2 * m - r)) * w₁)) =
      Algebra.trace E L (c * w₁ ^ (q ^ r) * w₂) := by
    rw [← trace_qFrob_pow_odd hr, qFrobEquiv_pow_apply, mul_pow, mul_pow, ← pow_mul, ← pow_add,
      ← pow_mul, ← pow_add, Nat.sub_add_cancel hrlt.le, pow_q_pow_two_mul_finrank,
      pow_q_pow_two_mul_finrank]; congr 1; ring
  rw [h1, h2]; ring

private lemma skewFrobMid_skew (hm : Odd (Module.finrank E L)) {d : L}
    (hd : d + d ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ Module.finrank E L) = 0)
    (u₂ v₂ : ConjSpace E L) :
    Algebra.trace E L (oddFrobLinearMap (E := E) hm d u₂ * (ConjSpace.toConj E L).symm v₂) +
      star (Algebra.trace E L
        (oddFrobLinearMap (E := E) hm d v₂ * (ConjSpace.toConj E L).symm u₂)) = 0 := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)); set m := Module.finrank E L
  obtain ⟨w₁, rfl⟩ := (ConjSpace.toConj E L).surjective u₂
  obtain ⟨w₂, rfl⟩ := (ConjSpace.toConj E L).surjective v₂
  simp only [oddFrobLinearMap_apply, AddEquiv.symm_apply_apply]
  rw [← trace_qFrob_pow_odd hm, qFrobEquiv_pow_apply, mul_pow, mul_pow, ← pow_mul, ← pow_add,
    ← two_mul, pow_q_pow_two_mul_finrank, ← map_add,
    show d * w₁ ^ (q ^ m) * w₂ + d ^ (q ^ m) * w₂ * w₁ ^ (q ^ m) =
      (d + d ^ (q ^ m)) * (w₁ ^ (q ^ m) * w₂) by ring, hd, zero_mul, map_zero]

private lemma evenUnitary_mem_center_of_pow_eq_one {a : Lˣ}
    (ha : (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) + 1) = 1) :
    evenUnitarySingerHom E L a ∈
      Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  obtain ⟨u, hu⟩ := mem_range_algebraMap_of_pow_card_eq_self (a : L) (by
    rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E),
      ← Nat.sub_add_cancel (show 1 ≤ q ^ 2 by nlinarith), pow_add,
      show q ^ 2 - 1 = (q + 1) * (q - 1) by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring,
      pow_mul, ha, one_pow, one_mul, pow_one])
  have hu1 : u * star u = 1 := (algebraMap E L).injective <| by
    rw [map_mul, ← starRingEnd_apply,
      FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField (σ := starRingEnd E),
      map_pow, hu, ← pow_succ', ha, map_one]
  have hainv : ((a⁻¹ : Lˣ) : L) = algebraMap E L (star u) := mul_left_cancel₀ a.ne_zero <| by
    rw [Units.mul_inv, ← hu, ← map_mul, hu1, map_one]
  rw [← hermitianScalarSubgroup_eq_center (evenUnitaryForm_isSymm E L)
    (evenUnitaryForm_separatingLeft E L)]
  exact ⟨⟨u, ⟨by rwa [mul_comm], hu1⟩⟩, Subtype.ext (LinearEquiv.ext fun ⟨_, _⟩ ↦
    Prod.ext (by simp [Algebra.smul_def, hu])
      ((ConjSpace.toConj E L).symm.injective (by simp [Algebra.smul_def, hainv])))⟩

private lemma center_le_evenUnitarySingerNormalizer :
    Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) ≤
      evenUnitarySingerNormalizer E L := by
  rw [← hermitianScalarSubgroup_eq_center (evenUnitaryForm_isSymm E L)
    (evenUnitaryForm_separatingLeft E L)]
  exact (hermitianScalarSubgroup_le_evenUnitarySinger E L).trans
    (by rw [evenUnitarySingerNormalizer_def]; exact le_sup_left)

private lemma evenUnitaryUnipotent_magic {S : ConjSpace E L →ₗ[E] L}
    (hS : ∀ u₂ v₂ : ConjSpace E L,
      Algebra.trace E L (S u₂ * (ConjSpace.toConj E L).symm v₂) +
        star (Algebra.trace E L (S v₂ * (ConjSpace.toConj E L).symm u₂)) = 0)
    {k : ℕ} {r : Fin k → Fin (2 * Module.finrank E L)} (hr : Function.Injective r)
    {c : Fin k → L} (hc_ne : ∃ t : Fin k, c t ≠ 0)
    (hS_eq : ∀ w : L, S (ConjSpace.toConj E L w) =
      ∑ t : Fin k, c t * w ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (r t).1))
    {a : Lˣ} {j : Fin (2 * Module.finrank E L)}
    (hmem : evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j.1 ∈
      (evenUnitarySingerNormalizer E L).map
        (MulAut.conj (evenUnitaryUnipotent S hS)).toMonoidHom) :
    Even j.1 ∧ ∀ t : Fin k,
      (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (r t).1 + 1) *
        (c t) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ j.1) = c t := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hq0 : q ≠ 0 := by omega
  have hS_ne : ∃ w₀ : L, S (ConjSpace.toConj E L w₀) ≠ 0 := by_contra fun h0 ↦ by
    push Not at h0; obtain ⟨t₀, ht₀⟩ := hc_ne
    exact ht₀ (frob_sparse_coeffs_zero hq
      (by have := Module.finrank_pos (R := E) (M := L); omega)
      (natCard_L_eq E L) hr (fun w ↦ by rw [← hS_eq w, h0 w]) t₀)
  obtain ⟨h', hh', hconj⟩ := hmem
  obtain ⟨⟨b, l⟩, rfl, _⟩ := evenUnitarySingerNormalizer_existsUnique_rep E L hh'
  have hcomm : (evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j.1).1 *
      (evenUnitaryUnipotent S hS).1 = (evenUnitaryUnipotent S hS).1 *
        (evenUnitarySingerHom E L b * evenUnitaryFrob E L ^ l.1).1 := by
    simpa only [Subgroup.coe_mul] using congrArg Subtype.val (mul_eq_of_eq_mul_inv hconj.symm)
  have h10 := congrArg (fun u : L × ConjSpace E L ↦ (ConjSpace.toConj E L).symm u.2)
    (DFunLike.congr_fun hcomm (1, 0))
  have hj_even : Even j.1 := by
    rcases Nat.even_or_odd j.1 with hev | ⟨r₀, hr₀⟩
    · exact hev
    · exfalso; rcases Nat.even_or_odd l.1 with ⟨s₀, hs₀⟩ | ⟨s₀, hs₀⟩
      · simp only [mul_apply_eq_comp, evenUnitaryUnipotent_apply, map_zero, add_zero,
          Subgroup.coe_mul, Subgroup.coe_pow, hr₀, hs₀, ← two_mul,
          evenUnitaryFrob_pow_two_mul_add_one_apply, evenUnitaryFrob_pow_two_mul_apply,
          evenUnitarySingerHom_apply, AddEquiv.symm_apply_apply, one_pow, mul_one] at h10
        rw [zero_pow (pow_ne_zero _ hq0), mul_zero] at h10; exact a⁻¹.ne_zero h10
      · obtain ⟨w₀, hw₀⟩ := hS_ne
        have h0w := congrArg (fun u : L × ConjSpace E L ↦ (ConjSpace.toConj E L).symm u.2)
          (DFunLike.congr_fun hcomm (0, ConjSpace.toConj E L w₀))
        simp only [mul_apply_eq_comp, evenUnitaryUnipotent_apply, zero_add, Subgroup.coe_mul,
          Subgroup.coe_pow, hr₀, hs₀, evenUnitaryFrob_pow_two_mul_add_one_apply,
          evenUnitarySingerHom_apply, AddEquiv.symm_apply_apply] at h0w
        rw [zero_pow (pow_ne_zero _ hq0), mul_zero] at h0w
        exact mul_ne_zero a⁻¹.ne_zero (pow_ne_zero _ hw₀) h0w
  obtain ⟨r₀, hr₀⟩ := hj_even; have hr₀' : j.1 = 2 * r₀ := by omega
  have hl_even : Even l.1 := by
    rcases Nat.even_or_odd l.1 with hev | ⟨s₀, hs₀⟩
    · exact hev
    · exfalso
      simp only [mul_apply_eq_comp, evenUnitaryUnipotent_apply, map_zero, add_zero,
        Subgroup.coe_mul, Subgroup.coe_pow, hr₀', hs₀, evenUnitaryFrob_pow_two_mul_apply,
        evenUnitaryFrob_pow_two_mul_add_one_apply, evenUnitarySingerHom_apply,
        AddEquiv.symm_apply_apply, one_pow, mul_one] at h10
      rw [zero_pow (pow_ne_zero _ hq0), mul_zero] at h10; exact b⁻¹.ne_zero h10.symm
  obtain ⟨s₀, hs₀⟩ := hl_even; have hs₀' : l.1 = 2 * s₀ := by omega
  have hu1 (u₁ : L) : (a : L) * u₁ ^ (q ^ j.1) = (b : L) * u₁ ^ (q ^ l.1) := by
    have h := congrArg Prod.fst (DFunLike.congr_fun hcomm (u₁, 0))
    simp only [mul_apply_eq_comp, evenUnitaryUnipotent_apply, map_zero, add_zero,
      Subgroup.coe_mul, Subgroup.coe_pow, hr₀', hs₀', evenUnitaryFrob_pow_two_mul_apply,
      evenUnitarySingerHom_apply, AddEquiv.symm_apply_apply] at h
    rw [zero_pow (pow_ne_zero _ hq0), mul_zero, map_zero, map_zero, add_zero] at h
    simpa only [← hr₀', ← hs₀'] using h
  have hab : a = b := Units.ext (by simpa using hu1 1)
  have hjl : j = l := by
    have hpow_eq : (qSqFrobAlgEquiv E L ^ r₀) = (qSqFrobAlgEquiv E L ^ s₀) := by
      ext u₁; rw [qSqFrobAlgEquiv_pow_apply, qSqFrobAlgEquiv_pow_apply]
      exact mul_left_cancel₀ a.ne_zero (by simpa only [hab, hr₀', hs₀'] using hu1 u₁)
    obtain ⟨m₀, hm₀⟩ := (orderOf_qSqFrobAlgEquiv E L ▸ orderOf_dvd_iff_zpow_eq_one.mpr (by
      rw [zpow_sub, zpow_natCast, zpow_natCast, hpow_eq, mul_inv_cancel]) :
      (Module.finrank E L : ℤ) ∣ (r₀ : ℤ) - s₀)
    have : r₀ < Module.finrank E L := by have := j.2; omega
    have : s₀ < Module.finrank E L := by have := l.2; omega
    have hm0 : m₀ = 0 := by nlinarith
    rw [hm0, mul_zero] at hm₀; exact Fin.ext (by omega)
  subst hab; subst hjl
  have hSw (w : L) : (a : L) * (S (ConjSpace.toConj E L w)) ^ (q ^ j.1) =
      S (ConjSpace.toConj E L (((a⁻¹ : Lˣ) : L) * w ^ (q ^ j.1))) := by
    have h := congrArg Prod.fst (DFunLike.congr_fun hcomm (0, ConjSpace.toConj E L w))
    simp only [mul_apply_eq_comp, evenUnitaryUnipotent_apply, zero_add, Subgroup.coe_mul,
      Subgroup.coe_pow, hr₀', evenUnitaryFrob_pow_two_mul_apply, evenUnitarySingerHom_apply,
      AddEquiv.symm_apply_apply] at h
    rw [zero_pow (pow_ne_zero _ hq0), mul_zero, zero_add] at h
    simpa only [← hr₀'] using h
  let shift : Fin k → Fin (2 * Module.finrank E L) :=
    fun t ↦ ⟨((r t).1 + j.1) % (2 * Module.finrank E L), Nat.mod_lt _ (by
      have := Module.finrank_pos (R := E) (M := L); omega)⟩
  have hshift_inj : Function.Injective shift := fun t₁ t₂ heq ↦ hr (Fin.ext <| by
    have hval := congrArg Fin.val heq; dsimp only [shift] at hval
    rw [← mod_sub_add_cancel (r t₁).2 j.2, ← mod_sub_add_cancel (r t₂).2 j.2, hval])
  refine ⟨⟨r₀, by omega⟩, fun t₀ ↦ ?_⟩
  have hd_eq : (a : L) * (c t₀) ^ (q ^ j.1) = c t₀ * ((a⁻¹ : Lˣ) : L) ^ (q ^ (r t₀).1) :=
    sub_eq_zero.mp <| frob_sparse_coeffs_zero hq
      (by have := Module.finrank_pos (R := E) (M := L); omega) (natCard_L_eq E L) hshift_inj
      (c := fun t ↦ (a : L) * (c t) ^ (q ^ j.1) - c t * ((a⁻¹ : Lˣ) : L) ^ (q ^ (r t).1))
      (fun w ↦ by
        have hstep := hSw w
        rw [hS_eq, hS_eq, ← qFrobEquiv_pow_apply E L j.1, map_sum, Finset.mul_sum] at hstep
        simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        refine (Finset.sum_congr rfl fun t _ ↦ by
          rw [qFrobEquiv_pow_apply, mul_pow, ← pow_mul, ← pow_add,
            ← pow_q_pow_mod ((r t).1 + j.1), mul_assoc]).symm.trans <| hstep.trans <|
          Finset.sum_congr rfl fun t _ ↦ by
            rw [mul_pow, ← pow_mul, ← pow_add, add_comm j.1 (r t).1,
              ← pow_q_pow_mod ((r t).1 + j.1), mul_assoc]) t₀
  calc (a : L) ^ (q ^ (r t₀).1 + 1) * (c t₀) ^ (q ^ j.1)
      = (a : L) * (c t₀) ^ (q ^ j.1) * (a : L) ^ (q ^ (r t₀).1) := by rw [pow_succ']; ring
    _ = c t₀ * (((a⁻¹ : Lˣ) : L) * (a : L)) ^ (q ^ (r t₀).1) := by
        rw [hd_eq, mul_pow, mul_assoc]
    _ = c t₀ := by rw [Units.inv_mul, one_pow, mul_one]

private lemma eq_zero_of_gen_pow_q_pow_eq {θ : Lˣ} (hθ : ∀ x : Lˣ, x ∈ Subgroup.zpowers θ)
    {j : Fin (2 * Module.finrank E L)}
    (hfix : (θ : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ j.1) = (θ : L)) :
    j.1 = 0 := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have hord : orderOf θ = q ^ (2 * Module.finrank E L) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_units, natCard_L_eq E L]
  by_contra hj0
  have h1 : θ ^ (q ^ j.1 - 1) = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact mul_left_cancel₀ θ.ne_zero (by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), hfix, mul_one])
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) hj0))
    (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)
  have hlt := Nat.pow_lt_pow_right (by omega : 1 < q) j.2
  have : 1 ≤ q ^ j.1 := Nat.one_le_pow _ _ (by omega); omega

private lemma evenUnitary_conj_inf_eq_center (g : hermitianUnitarySubgroup (evenUnitaryForm E L))
    (hsub : ∀ (a : Lˣ) (j : Fin (2 * Module.finrank E L)),
      evenUnitarySingerHom E L a * evenUnitaryFrob E L ^ j.1 ∈
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g).toMonoidHom →
      j.1 = 0 ∧ (a : L) ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) + 1) = 1) :
    evenUnitarySingerNormalizer E L ⊓
      (evenUnitarySingerNormalizer E L).map (MulAut.conj g).toMonoidHom =
        Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) :=
  le_antisymm (fun _ ⟨hh, hhg⟩ ↦ by
    obtain ⟨⟨a, j⟩, rfl, _⟩ := evenUnitarySingerNormalizer_existsUnique_rep E L hh
    obtain ⟨hj0, ha1⟩ := hsub a j hhg
    rw [hj0, pow_zero, mul_one]; exact evenUnitary_mem_center_of_pow_eq_one ha1)
    (le_inf center_le_evenUnitarySingerNormalizer
      (center_le_map_conj center_le_evenUnitarySingerNormalizer g))

variable (E L)

/-- Single-conjugate theorem for `[L : E] = 1` (`GU_2(q)`). -/
theorem exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_one
    (hm : Module.finrank E L = 1) :
    ∃ g : hermitianUnitarySubgroup (evenUnitaryForm E L),
      evenUnitarySingerNormalizer E L ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) := by
  obtain ⟨d₀, hd₀_ne, hd₀_tr⟩ := exists_add_star_eq_zero_ne_zero (E := E)
  let d : L := algebraMap E L d₀
  have hd_tr : d + d ^ (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
      Module.finrank E L) = 0 := by
    rw [hm, pow_one, ← qFrobEquiv_apply E L, qFrobEquiv_algebraMap, ← map_add, hd₀_tr, map_zero]
  have hm_odd : Odd (Module.finrank E L) := ⟨0, by omega⟩
  refine ⟨evenUnitaryUnipotent (oddFrobLinearMap (E := E) (L := L) hm_odd d)
    (skewFrobMid_skew hm_odd hd_tr), evenUnitary_conj_inf_eq_center _ fun a j hhg ↦ ?_⟩
  obtain ⟨⟨r₀, hr₀⟩, hcoeff⟩ := evenUnitaryUnipotent_magic (skewFrobMid_skew hm_odd hd_tr)
    (r := fun _ : Fin 1 ↦ ⟨1, by omega⟩) (fun x y _ ↦ Subsingleton.elim x y)
    (c := fun _ ↦ d) ⟨0, (map_ne_zero (algebraMap E L)).mpr hd₀_ne⟩
    (fun w ↦ by simp [oddFrobLinearMap_apply, hm]) hhg
  have hj0 : j.1 = 0 := by have := j.2; omega
  have h0 := hcoeff 0; simp only [hj0, pow_zero, pow_one] at h0
  exact ⟨hj0, mul_right_cancel₀ ((map_ne_zero (algebraMap E L)).mpr hd₀_ne)
    (by rw [one_mul]; exact h0)⟩

/-- Two-conjugate theorem for `[L : E] = 2` (`GU_4(q)`). -/
theorem exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_two
    (hm : Module.finrank E L = 2) :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (evenUnitaryForm E L),
      evenUnitarySingerNormalizer E L ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g₁).toMonoidHom ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have h1_odd : Odd 1 := ⟨0, rfl⟩; have h1_lt : 1 < 2 * Module.finrank E L := by omega
  let g₁ := evenUnitaryUnipotent (skewFrobPair (E := E) (L := L) h1_odd h1_lt 1)
    (skewFrobPair_skew h1_odd h1_lt 1)
  let g₂ := evenUnitaryUnipotent (skewFrobPair (E := E) (L := L) h1_odd h1_lt (θ : L))
    (skewFrobPair_skew h1_odd h1_lt (θ : L))
  let r : Fin 2 → Fin (2 * Module.finrank E L) := ![⟨1, by omega⟩, ⟨3, by omega⟩]
  have hr : Function.Injective r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
  refine ⟨g₁, g₂, le_antisymm ?_ (le_inf (le_inf center_le_evenUnitarySingerNormalizer
    (center_le_map_conj center_le_evenUnitarySingerNormalizer g₁))
    (center_le_map_conj center_le_evenUnitarySingerNormalizer g₂))⟩
  rintro h ⟨⟨hh, hhg₁⟩, hhg₂⟩
  obtain ⟨⟨a, j⟩, rfl, _⟩ := evenUnitarySingerNormalizer_existsUnique_rep E L hh
  have hS_repr (x w : L) : skewFrobPair (E := E) h1_odd h1_lt x (ConjSpace.toConj E L w) =
      ∑ t : Fin 2, (![x, -(x ^ (q ^ 3))] t) * w ^ (q ^ (r t).1) := by
    rw [skewFrobPair_apply, show 2 * Module.finrank E L - 1 = 3 by omega, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, r, neg_mul, sub_eq_add_neg]; rfl
  obtain ⟨_, hc₁⟩ := evenUnitaryUnipotent_magic (skewFrobPair_skew h1_odd h1_lt 1) hr
    (c := ![1, -((1 : L) ^ (q ^ 3))]) ⟨0, by simp⟩ (hS_repr 1) hhg₁
  obtain ⟨_, hc₂⟩ := evenUnitaryUnipotent_magic (skewFrobPair_skew h1_odd h1_lt (θ : L)) hr
    (c := ![(θ : L), -((θ : L) ^ (q ^ 3))]) ⟨0, by simp⟩ (hS_repr (θ : L)) hhg₂
  have ha1 : (a : L) ^ (q + 1) = 1 := by
    have h0 := hc₁ 0; dsimp only [r, Matrix.cons_val_zero] at h0
    rw [pow_one, one_pow, mul_one] at h0; exact h0
  have hθ_fix : (θ : L) ^ (q ^ j.1) = (θ : L) := by
    have h0 := hc₂ 0; dsimp only [r, Matrix.cons_val_zero] at h0
    rw [pow_one, ha1, one_mul] at h0; exact h0
  rw [eq_zero_of_gen_pow_q_pow_eq hθ hθ_fix, pow_zero, mul_one]
  exact evenUnitary_mem_center_of_pow_eq_one ha1

/-- Single-conjugate theorem for `3 ≤ [L : E]` (`GU_{2m}(q)`, `m ≥ 3`). -/
theorem exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_three_le
    (hm : 3 ≤ Module.finrank E L) :
    ∃ g : hermitianUnitarySubgroup (evenUnitaryForm E L),
      evenUnitarySingerNormalizer E L ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) := by
  set q := Nat.card ((starRingEnd E).eqLocusField (RingHom.id E))
  have hq : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
    (σ := starRingEnd E)
  have h1_odd : Odd 1 := ⟨0, rfl⟩; have h1_lt : 1 < 2 * Module.finrank E L := by omega
  have h3_odd : Odd 3 := ⟨1, rfl⟩
  have hpow3 {x : L} (hx : x ^ (q + 1) = 1) : x ^ (q ^ 3 + 1) = 1 := by
    obtain ⟨t, ht⟩ := by simpa using h3_odd.nat_add_dvd_pow_add_pow q 1
    rw [ht, pow_mul, hx, one_pow]
  by_cases hm3 : Module.finrank E L = 3
  · have hm_odd : Odd (Module.finrank E L) := ⟨1, by omega⟩
    set σL : L →+* L := (qFrobEquiv E L ^ Module.finrank E L).toRingHom
    have hσ : FiniteField.IsQuadraticInvolution σL := odd_frob_isQuadraticInvolution hm_odd
    have hcardL₀ : Nat.card (σL.eqLocusField (RingHom.id L)) = q ^ 3 :=
      Nat.pow_left_injective (by omega : 2 ≠ 0) <| by
        have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σL)
        rw [natCard_L_eq E L, hm3, show 2 * 3 = 3 * 2 by rfl, pow_mul] at hsq; exact hsq.symm
    obtain ⟨d, hd_tr, hd_nfix⟩ : ∃ d : L, d + d ^ (q ^ 3) = 0 ∧ d ^ (q ^ 2) ≠ d := by
      classical
      let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite E
      let A : Finset L := Finset.univ.filter fun x : L ↦ σL.relTrace hσ.involutive x = 0
      let B : Finset L := (Finset.univ : Finset E).image (algebraMap E L)
      have hA : A.card = q ^ 3 := by
        rw [show A.card = Nat.card {x : L // σL.relTrace hσ.involutive x = 0} by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
          FiniteField.IsQuadraticInvolution.natCard_relTrace_fiber (σ := σL) 0, hcardL₀]
      have hB : B.card ≤ q ^ 2 := Finset.card_image_le.trans (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
            (σ := starRingEnd E)])
      obtain ⟨d, hdA, hdB⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (hB.trans_lt (by rw [hA]; exact Nat.pow_lt_pow_right (by omega) (by omega)))
      have hd0 : d + d ^ (q ^ 3) = 0 := by
        have h0 := congrArg Subtype.val (Finset.mem_filter.mp hdA).2
        rw [RingHom.coe_relTrace_apply, ZeroMemClass.coe_zero] at h0
        simp only [σL, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, qFrobEquiv_pow_apply,
          hm3] at h0; exact h0
      refine ⟨d, hd0, fun hf ↦ hdB ?_⟩
      obtain ⟨c, rfl⟩ := mem_range_algebraMap_of_pow_card_eq_self d (by
        rw [FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
          (σ := starRingEnd E)]; exact hf)
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    let S := skewFrobPair (E := E) (L := L) h1_odd h1_lt 1 +
      oddFrobLinearMap (E := E) (L := L) hm_odd d
    have hS_skew := skew_add (skewFrobPair_skew h1_odd h1_lt 1)
      (skewFrobMid_skew hm_odd (by rw [hm3]; exact hd_tr))
    let r : Fin 3 → Fin (2 * Module.finrank E L) := ![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨3, by omega⟩]
    have hr : Function.Injective r := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢
    refine ⟨evenUnitaryUnipotent S hS_skew, evenUnitary_conj_inf_eq_center _ fun a j hhg ↦ ?_⟩
    obtain ⟨⟨r₀, hr₀⟩, hc⟩ := evenUnitaryUnipotent_magic hS_skew hr
      (c := ![1, -((1 : L) ^ (q ^ 5)), d]) ⟨0, by simp⟩
      (fun w ↦ by
        rw [show S (ConjSpace.toConj E L w) = _ from LinearMap.add_apply _ _ _,
          skewFrobPair_apply, oddFrobLinearMap_apply, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, r, neg_mul,
          sub_eq_add_neg]
        rw [show 2 * Module.finrank E L - 1 = 5 by omega, hm3]) hhg
    have ha1 : (a : L) ^ (q + 1) = 1 := by
      have h0 := hc 0; dsimp only [r, Matrix.cons_val_zero] at h0
      rw [pow_one, one_pow, mul_one] at h0; exact h0
    have hd_fix : d ^ (q ^ j.1) = d := by
      have h2 := hc 2; dsimp only [r, Matrix.cons_val] at h2
      rw [hpow3 ha1, one_mul] at h2; exact h2
    refine ⟨?_, ha1⟩
    have := j.2
    rcases (by omega : j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 4) with h0 | h2 | h4
    · exact h0
    · exact absurd (by simpa [h2] using hd_fix) hd_nfix
    · rw [h4] at hd_fix; have h6 := congrArg (· ^ (q ^ 2)) hd_fix
      rw [← pow_mul, ← pow_add, show 4 + 2 = 2 * Module.finrank E L by omega,
        pow_q_pow_two_mul_finrank] at h6
      exact absurd h6.symm hd_nfix
  · obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
    have h3_lt : 3 < 2 * Module.finrank E L := by omega
    let S := skewFrobPair (E := E) (L := L) h1_odd h1_lt 1 +
      skewFrobPair (E := E) (L := L) h3_odd h3_lt (θ : L)
    have hS_skew := skew_add (skewFrobPair_skew h1_odd h1_lt 1)
      (skewFrobPair_skew h3_odd h3_lt (θ : L))
    let r : Fin 4 → Fin (2 * Module.finrank E L) :=
      ![⟨1, by omega⟩, ⟨2 * Module.finrank E L - 1, by omega⟩,
        ⟨3, by omega⟩, ⟨2 * Module.finrank E L - 3, by omega⟩]
    have hr : Function.Injective r := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [r, Fin.ext_iff] at hij ⊢ <;> omega
    refine ⟨evenUnitaryUnipotent S hS_skew, evenUnitary_conj_inf_eq_center _ fun a j hhg ↦ ?_⟩
    obtain ⟨_, hc⟩ := evenUnitaryUnipotent_magic hS_skew hr
      (c := ![1, -((1 : L) ^ (q ^ (2 * Module.finrank E L - 1))), (θ : L),
        -((θ : L) ^ (q ^ (2 * Module.finrank E L - 3)))]) ⟨0, by simp⟩
      (fun w ↦ by
        rw [show S (ConjSpace.toConj E L w) = _ from LinearMap.add_apply _ _ _,
          skewFrobPair_apply, skewFrobPair_apply, Fin.sum_univ_four]
        dsimp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) hhg
    have ha1 : (a : L) ^ (q + 1) = 1 := by
      have h0 := hc 0; dsimp only [r, Matrix.cons_val_zero] at h0
      rw [pow_one, one_pow, mul_one] at h0; exact h0
    have hθ_fix : (θ : L) ^ (q ^ j.1) = (θ : L) := by
      have h2 := hc 2; dsimp only [r, Matrix.cons_val] at h2
      rw [hpow3 ha1, one_mul] at h2; exact h2
    exact ⟨eq_zero_of_gen_pow_q_pow_eq hθ hθ_fix, ha1⟩

/-- Unified two-conjugate theorem for every even degree `2 * [L : E]`. -/
theorem exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center :
    ∃ g₁ g₂ : hermitianUnitarySubgroup (evenUnitaryForm E L),
      evenUnitarySingerNormalizer E L ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g₁).toMonoidHom ⊓
        (evenUnitarySingerNormalizer E L).map (MulAut.conj g₂).toMonoidHom =
          Subgroup.center (hermitianUnitarySubgroup (evenUnitaryForm E L)) := by
  have hm_pos : 0 < Module.finrank E L := Module.finrank_pos
  by_cases hm3 : 3 ≤ Module.finrank E L
  · exact two_conj_of_one_conj center_le_evenUnitarySingerNormalizer
      (exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_three_le E L hm3)
  · rcases (by omega : Module.finrank E L = 1 ∨ Module.finrank E L = 2) with hm1 | hm2
    · exact two_conj_of_one_conj center_le_evenUnitarySingerNormalizer
        (exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_one E L hm1)
    · exact exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_two E L hm2
end EvenUnitaryBaseSize

/-! ### 3. `Subgroup.baseSize` Corollaries and Matrix Transport -/

section EvenBaseSizeAndMatrixTransport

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

/-- Base-size bound `b_H(GU_2(q)) ≤ 2` for `[L : E] = 1`. -/
theorem baseSize_evenUnitarySingerNormalizer_le_two_of_eq_one (hm : Module.finrank E L = 1) :
    PaperLib.Subgroup.baseSize (evenUnitarySingerNormalizer E L) ≤ 2 :=
  let ⟨_, hg⟩ := exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_eq_one E L hm
  baseSize_le_two_of_conj_inf_eq_center center_le_evenUnitarySingerNormalizer hg

/-- Base-size bound `b_H(GU_{2m}(q)) ≤ 2` for `m ≥ 3`. -/
theorem baseSize_evenUnitarySingerNormalizer_le_two (hm : 3 ≤ Module.finrank E L) :
    PaperLib.Subgroup.baseSize (evenUnitarySingerNormalizer E L) ≤ 2 :=
  let ⟨_, hg⟩ := exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_three_le E L hm
  baseSize_le_two_of_conj_inf_eq_center center_le_evenUnitarySingerNormalizer hg

/-- Base-size bound `b_H(GU_{2m}(q)) ≤ 3` for every even-degree unitary Singer normalizer. -/
theorem baseSize_evenUnitarySingerNormalizer_le_three :
    PaperLib.Subgroup.baseSize (evenUnitarySingerNormalizer E L) ≤ 3 :=
  let ⟨_, _, hg⟩ := exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center E L
  baseSize_le_three_of_two_conj_inf_eq_center center_le_evenUnitarySingerNormalizer hg

variable {E L}

/-- Matrix-group transport of the single-conjugate intersection theorem for even `2m ≥ 6`. -/
theorem exists_conj_inf_map_evenUnitarySingerNormalizer_eq_center_of_three_le
    {d : ℕ} (hm : 3 ≤ Module.finrank E L) (b : Module.Basis (Fin d) E (L × ConjSpace E L))
    (hb : ∀ i j, evenUnitaryForm E L (b i) (b j) = if i = j then 1 else 0) :
    let H := (evenUnitarySingerNormalizer E L).map (hermitianUnitaryEquivMatrix b hb).toMonoidHom
    ∃ g : Matrix.unitaryGroup (Fin d) E,
      H ⊓ H.map (MulAut.conj g).toMonoidHom = Subgroup.center (Matrix.unitaryGroup (Fin d) E) :=
  exists_conj_inf_map_eq_center (hermitianUnitaryEquivMatrix b hb)
    (exists_conj_inf_evenUnitarySingerNormalizer_eq_center_of_three_le E L hm)

/-- Matrix-group transport of the unified two-conjugate intersection theorem for all even `2m`. -/
theorem exists_two_conj_inf_map_evenUnitarySingerNormalizer_eq_center
    {d : ℕ} (b : Module.Basis (Fin d) E (L × ConjSpace E L))
    (hb : ∀ i j, evenUnitaryForm E L (b i) (b j) = if i = j then 1 else 0) :
    let H := (evenUnitarySingerNormalizer E L).map (hermitianUnitaryEquivMatrix b hb).toMonoidHom
    ∃ g₁ g₂ : Matrix.unitaryGroup (Fin d) E,
      H ⊓ H.map (MulAut.conj g₁).toMonoidHom ⊓ H.map (MulAut.conj g₂).toMonoidHom =
        Subgroup.center (Matrix.unitaryGroup (Fin d) E) :=
  exists_two_conj_inf_map_eq_center (hermitianUnitaryEquivMatrix b hb)
    (exists_two_conj_inf_evenUnitarySingerNormalizer_eq_center E L)

/-- Matrix-group base-size bound `≤ 2` for even `2m ≥ 6`. -/
theorem baseSize_map_evenUnitarySingerNormalizer_le_two
    {d : ℕ} (hm : 3 ≤ Module.finrank E L) (b : Module.Basis (Fin d) E (L × ConjSpace E L))
    (hb : ∀ i j, evenUnitaryForm E L (b i) (b j) = if i = j then 1 else 0) :
    PaperLib.Subgroup.baseSize ((evenUnitarySingerNormalizer E L).map
      (hermitianUnitaryEquivMatrix b hb).toMonoidHom) ≤ 2 := by
  rw [PaperLib.Subgroup.baseSize_map_mulEquiv]
  exact baseSize_evenUnitarySingerNormalizer_le_two E L hm

/-- Matrix-group base-size bound `≤ 3` for all even `2m`. -/
theorem baseSize_map_evenUnitarySingerNormalizer_le_three
    {d : ℕ} (b : Module.Basis (Fin d) E (L × ConjSpace E L))
    (hb : ∀ i j, evenUnitaryForm E L (b i) (b j) = if i = j then 1 else 0) :
    PaperLib.Subgroup.baseSize ((evenUnitarySingerNormalizer E L).map
      (hermitianUnitaryEquivMatrix b hb).toMonoidHom) ≤ 3 := by
  rw [PaperLib.Subgroup.baseSize_map_mulEquiv]
  exact baseSize_evenUnitarySingerNormalizer_le_three E L

end EvenBaseSizeAndMatrixTransport
end SingerCycle
