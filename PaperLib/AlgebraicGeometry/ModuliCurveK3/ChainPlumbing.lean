module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.EllipticPlumbing

/-!
# Formal Global Sections and `π`-adic Lifting on a Smoothed Elliptic Chain

Given an algebraically closed field `K`, a genus-`1` function field `E / K`, three pairwise
distinct places `O, p, q : Place K E`, and uniformizers `up` at `p` and `uq` at `q`, we define
and analyze the formal global section spaces of the `A_{e-1}`-smoothed chain of `g` copies of `E`:

* `AlgebraicGeometry.chainSpecialSpace`: special-fiber sections `s₀ : Fin g → L_E(d₀ m · O)`
  matching at every node (`s₀ i (q) = s₀ (i + 1) (p)`), of dimension `d₀ * m * g + 1 - g` for
  `g ≥ 1` and `m ≥ 1` (`finrank_chainSpecialSpace`).
* `AlgebraicGeometry.chainSectionSpace`: formal sections `s : Fin g → E⟦π⟧` satisfying the
  smooth pole bound at `O` and `A_{e-1}` node gluing in `nodeSubring K e` across every bridge.
* `AlgebraicGeometry.exists_chainSection_lift`: formal `π`-adic lifting from `chainSpecialSpace`
  to `chainSectionSpace` for all `e ≥ 1` and `m ≥ 1`.
* `AlgebraicGeometry.chainSectionSpace_decomp`: for `m ≥ 3`,
  `chainSectionSpace e g m = xChain · chainSectionSpace e g (m - 1) + chainSectionSpace e g 2`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section ChainSections

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The special-fiber section space `H⁰(C₀, O(d₀ m · ∑ O_i))` on the `g`-component elliptic
chain: tuples `s₀ : Fin g → E` lying in `L_E(d₀ m · O)` on each component and matching
at every node `s₀ i (q) = s₀ (i + 1) (p)`. -/
noncomputable def chainSpecialSpace (g : ℕ) (m : ℕ) : Submodule K (Fin g → E) where
  carrier :=
    { s0 | (∀ i : Fin g,
          s0 i ∈ riemannRochSpace
            (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O)) ∧
      (∀ (i : ℕ) (hi : i + 1 < g),
          (placeLaurentHom hE q huq (s0 ⟨i, by omega⟩)).coeff 0 =
            (placeLaurentHom hE p hup (s0 ⟨i + 1, hi⟩)).coeff 0) }
  zero_mem' := ⟨fun _ ↦ Submodule.zero_mem _, fun _ _ ↦ by simp⟩
  add_mem' := fun ha hb ↦ ⟨fun i ↦ Submodule.add_mem _ (ha.1 i) (hb.1 i), fun i hi ↦ by
    simp only [Pi.add_apply, map_add, HahnSeries.coeff_add, ha.2 i hi, hb.2 i hi]⟩
  smul_mem' := fun c _ ha ↦ ⟨fun i ↦ Submodule.smul_mem _ c (ha.1 i), fun i hi ↦ by
    have := ha.2 i hi
    simp only [Pi.smul_apply, ← placeCoeffLinear_apply, map_smul]
    rw [placeCoeffLinear_apply, placeCoeffLinear_apply, this]⟩

@[simp]
theorem mem_chainSpecialSpace_iff {g m : ℕ} {s0 : Fin g → E} :
    s0 ∈ chainSpecialSpace hE O hup huq g m ↔
      (∀ i : Fin g,
        s0 i ∈ riemannRochSpace
          (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O)) ∧
      (∀ (i : ℕ) (hi : i + 1 < g),
        (placeLaurentHom hE q huq (s0 ⟨i, by omega⟩)).coeff 0 =
          (placeLaurentHom hE p hup (s0 ⟨i + 1, hi⟩)).coeff 0) :=
  Iff.rfl

/-- **Dimension of the special-fiber section space**: for `g ≥ 1` and `m ≥ 1`,
`dim_K (chainSpecialSpace g m) = d₀ * m * g + 1 - g`. -/
theorem finrank_chainSpecialSpace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) :
    Module.finrank K (chainSpecialSpace hE O hup huq g m) =
      ellipticPoleDegree K * m * g + 1 - g := by
  let d0 := ellipticPoleDegree K
  have hd0 : 4 ≤ d0 := four_le_ellipticPoleDegree K
  let D : Divisor K E := ((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O
  have hdegO : Divisor.degree (WeilDivisor.ofPoint O) = 1 := by
    rw [Divisor.degree_ofPoint, O.degree_eq_one_of_isAlgClosed_of_isFunctionField hE]; rfl
  have : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
  have hdimD : Module.finrank K (riemannRochSpace D) = d0 * m := by
    have hdegD : Divisor.degree D = ((d0 * m : ℕ) : ℤ) := by
      simp only [D, map_zsmul, hdegO, smul_eq_mul, mul_one]
    have hpos : 0 < Divisor.degree D := by
      rw [hdegD]
      have : 1 ≤ d0 * m := Nat.mul_pos (by omega) hm
      omega
    have := Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed hgE hpos
    rw [Divisor.dim_def, hdegD] at this
    exact_mod_cast this
  let δ : (Fin g → riemannRochSpace D) →ₗ[K] (Fin (g - 1) → K) :=
    { toFun := fun s i ↦
        placeCoeffLinear hE q huq 0 (s ⟨i.1, by omega⟩).1 -
          placeCoeffLinear hE p hup 0 (s ⟨i.1 + 1, by omega⟩).1
      map_add' := fun a b ↦ by ext i; simp; ring
      map_smul' := fun c a ↦ by
        ext i
        simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply,
          smul_sub] }
  have hδ_surj : Function.Surjective δ := by
    intro v
    have hlift_pt : ∀ (a b : K), ∃ f : riemannRochSpace D,
        (placeLaurentHom hE p hup f.1).coeff 0 = a ∧
        (placeLaurentHom hE q huq f.1).coeff 0 = b := by
      intro a b
      have hdm : 4 ≤ d0 * m := by
        have := Nat.mul_le_mul hd0 hm; simpa using this
      obtain ⟨f, hf, hfp, hfq⟩ :=
        exists_principal_part_lift_zero_const hE hgE hOp hOq hpq hup huq hdm 0
          (fun _ ↦ a) (fun _ ↦ b)
      have hfD : f ∈ riemannRochSpace D := by simpa [D] using hf
      exact ⟨⟨f, hfD⟩, by simpa using hfp 0, by simpa using hfq 0⟩
    let chooseS : Fin g → riemannRochSpace D := fun i ↦
      if hi : i.1 < g - 1 then
        Classical.choose (hlift_pt 0 (v ⟨i.1, hi⟩))
      else 0
    refine ⟨chooseS, ?_⟩
    ext i
    have hi1 : i.1 < g - 1 := i.2
    have h1 : (placeLaurentHom hE q huq (chooseS ⟨i.1, by omega⟩).1).coeff 0 = v i := by
      dsimp only [chooseS]
      simp only [hi1, ↓reduceDIte]
      exact (Classical.choose_spec (hlift_pt 0 (v i))).2
    have h2 : (placeLaurentHom hE p hup (chooseS ⟨i.1 + 1, by omega⟩).1).coeff 0 = 0 := by
      dsimp only [chooseS]
      by_cases hi2 : i.1 + 1 < g - 1
      · simp only [hi2, ↓reduceDIte]
        exact (Classical.choose_spec (hlift_pt 0 (v ⟨i.1 + 1, hi2⟩))).1
      · simp only [hi2, ↓reduceDIte]; simp
    change placeCoeffLinear hE q huq 0 _ - placeCoeffLinear hE p hup 0 _ = v i
    rw [placeCoeffLinear_apply, placeCoeffLinear_apply, h1, h2, sub_zero]
  let eEquiv : chainSpecialSpace hE O hup huq g m ≃ₗ[K] LinearMap.ker δ :=
    { toFun := fun s ↦ ⟨fun i ↦ ⟨s.1 i, s.2.1 i⟩, by
        rw [LinearMap.mem_ker]; ext i
        change placeCoeffLinear hE q huq 0 (s.1 ⟨i.1, by omega⟩) -
          placeCoeffLinear hE p hup 0 (s.1 ⟨i.1 + 1, by omega⟩) = 0
        rw [placeCoeffLinear_apply, placeCoeffLinear_apply, s.2.2 i.1 (by omega), sub_self]⟩
      invFun := fun s ↦ ⟨fun i ↦ (s.1 i).1, fun i ↦ (s.1 i).2, fun i hi ↦ by
        have h0 := congrFun s.2 ⟨i, by omega⟩
        change placeCoeffLinear hE q huq 0 (s.1 ⟨i, by omega⟩).1 -
          placeCoeffLinear hE p hup 0 (s.1 ⟨i + 1, hi⟩).1 = 0 at h0
        rw [placeCoeffLinear_apply, placeCoeffLinear_apply, sub_eq_zero] at h0
        exact h0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eEquiv.finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker δ
  have hrange : LinearMap.range δ = ⊤ := LinearMap.range_eq_top.mpr hδ_surj
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank K (Fin g → riemannRochSpace D) = d0 * m * g := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hdimD, mul_comm]
  have hcod : Module.finrank K (Fin (g - 1) → K) = g - 1 := by simp
  have hprod : g ≤ d0 * m * g := by
    have : 1 ≤ d0 * m := Nat.mul_pos (by omega) hm
    exact Nat.le_mul_of_pos_left g this
  rw [hdom, hcod] at hrn
  dsimp only [d0] at hrn hprod
  omega

/-- Special-fiber `m ≥ 3` decomposition: every `s0 ∈ chainSpecialSpace g m` (`m ≥ 3`)
decomposes as `s0 = (fun _ ↦ fE) * q + r` with `q ∈ chainSpecialSpace g (m - 1)` and
`r ∈ chainSpecialSpace g 2`. -/
theorem chainSpecialSpace_decomp (hgE : genus K E = 1)
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {g m : ℕ} (hm : 3 ≤ m)
    {s0 : Fin g → E} (hs0 : s0 ∈ chainSpecialSpace hE O hup huq g m) :
    ∃ q0 ∈ chainSpecialSpace hE O hup huq g (m - 1),
    ∃ r0 ∈ chainSpecialSpace hE O hup huq g 2,
      ∀ i : Fin g, s0 i = fE * q0 i + r0 i := by
  let d0 := ellipticPoleDegree K
  have hd0 : 4 ≤ d0 := four_le_ellipticPoleDegree K
  have hfE_ne : fE ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at hfE_ord; omega
  have hfE_p0 : (placeLaurentHom hE p hup fE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega)
  have hfE_q0 : (placeLaurentHom hE q huq fE).coeff 0 = 0 :=
    coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega)
  have hraw : ∀ i : Fin g,
      ∃ qr : E × E,
        qr.1 ∈ riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O) ∧
        qr.2 ∈ riemannRochSpace (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O) ∧
        s0 i = fE * qr.1 + qr.2 := fun i ↦ by
    obtain ⟨q1, hq1, r1, hr1, heq⟩ :=
      elliptic_mul_decomp hE hgE hd0 hfE_mem hfE_ord hm (s0 i) (hs0.1 i)
    exact ⟨⟨q1, r1⟩, hq1, hr1, heq⟩
  let qRaw : Fin g → E := fun i ↦ (Classical.choose (hraw i)).1
  let rRaw : Fin g → E := fun i ↦ (Classical.choose (hraw i)).2
  have hqRaw : ∀ i, qRaw i ∈ riemannRochSpace
      (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O) := fun i ↦
    (Classical.choose_spec (hraw i)).1
  have hrRaw : ∀ i, rRaw i ∈ riemannRochSpace
      (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O) := fun i ↦
    (Classical.choose_spec (hraw i)).2.1
  have heqRaw : ∀ i, s0 i = fE * qRaw i + rRaw i := fun i ↦
    (Classical.choose_spec (hraw i)).2.2
  let shift : ℕ → K := Nat.rec 0 fun n prev ↦
    if h : n + 1 < g then
      prev + ((placeLaurentHom hE p hup (qRaw ⟨n + 1, h⟩)).coeff 0 -
        (placeLaurentHom hE q huq (qRaw ⟨n, by omega⟩)).coeff 0)
    else 0
  let q0 : Fin g → E := fun i ↦ qRaw i - algebraMap K E (shift i.1)
  let r0 : Fin g → E := fun i ↦ rRaw i + (shift i.1) • fE
  have hconst_mem : ∀ (N : ℕ) (a : K),
      algebraMap K E a ∈ riemannRochSpace ((N : ℤ) • WeilDivisor.ofPoint O) := by
    intro N a
    by_cases ha : a = 0
    · rw [ha, map_zero]; exact Submodule.zero_mem _
    have hne_a : algebraMap K E a ≠ 0 :=
      fun h0 ↦ ha ((algebraMap K E).injective (by rwa [map_zero]))
    rw [mem_riemannRochSpace_iff_neg_le_ord hne_a]
    intro P
    rw [P.ord_algebraMap a]
    by_cases hPO : P = O
    · rw [hPO]; simp [WeilDivisor.coeff_ofPoint_self]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hPO]
  have hfE_mem2 : fE ∈ riemannRochSpace (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O) :=
    riemannRochSpace_mono
      (fun P ↦ by
        change (d0 : ℤ) * (WeilDivisor.ofPoint O).coeff P ≤
          (((2 * d0 : ℕ) : ℤ) * (WeilDivisor.ofPoint O).coeff P)
        by_cases hPO : P = O
        · rw [hPO]; simp [WeilDivisor.coeff_ofPoint_self]; omega
        · simp [WeilDivisor.coeff_ofPoint_of_ne hPO]) hfE_mem
  have hmul_zero_p : ∀ (w : E),
      w ∈ riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O) →
      (placeLaurentHom hE p hup (fE * w)).coeff 0 = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hge_w : 0 ≤ p.ord w := by
      have := (mem_riemannRochSpace_iff_neg_le_ord hw0).mp hw p
      by_cases hOp : p = O
      · rw [hOp] at hfE_p; omega
      · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hOp, mul_zero] at this
        omega
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup (mul_ne_zero hfE_ne hw0)
      (by rw [p.ord_mul hfE_ne hw0]; omega)
  have hmul_zero_q : ∀ (w : E),
      w ∈ riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O) →
      (placeLaurentHom hE q huq (fE * w)).coeff 0 = 0 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hge_w : 0 ≤ q.ord w := by
      have := (mem_riemannRochSpace_iff_neg_le_ord hw0).mp hw q
      by_cases hOq : q = O
      · rw [hOq] at hfE_q; omega
      · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hOq, mul_zero] at this
        omega
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq (mul_ne_zero hfE_ne hw0)
      (by rw [q.ord_mul hfE_ne hw0]; omega)
  have hconst_laurent : ∀ a : K, (algebraMap K (LaurentSeries K) a).coeff 0 = a := by
    intro a
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.coeff_single_same 0 a
  refine ⟨q0, ⟨fun i ↦ Submodule.sub_mem
      (riemannRochSpace (((d0 * (m - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint O))
      (hqRaw i) (hconst_mem _ _), fun i hi ↦ ?_⟩,
    r0, ⟨fun i ↦ by
      have hcomm : d0 * 2 = 2 * d0 := mul_comm d0 2
      change rRaw i + shift i.1 • fE ∈
        riemannRochSpace (((d0 * 2 : ℕ) : ℤ) • WeilDivisor.ofPoint O)
      rw [hcomm]
      exact Submodule.add_mem (riemannRochSpace (((2 * d0 : ℕ) : ℤ) • WeilDivisor.ofPoint O))
        (hrRaw i) (Submodule.smul_mem _ _ hfE_mem2), fun i hi ↦ ?_⟩,
    fun i ↦ ?_⟩
  · simp only [q0, map_sub, HahnSeries.coeff_sub, AlgHom.commutes, hconst_laurent]
    have hsh : shift (i + 1) = shift i +
        ((placeLaurentHom hE p hup (qRaw ⟨i + 1, hi⟩)).coeff 0 -
         (placeLaurentHom hE q huq (qRaw ⟨i, by omega⟩)).coeff 0) := by
      change (if h : i + 1 < g then _ else 0) = _
      simp only [hi, ↓reduceDIte]
      rfl
    rw [hsh]
    ring
  · have h1 : (placeLaurentHom hE q huq (r0 ⟨i, by omega⟩)).coeff 0 =
        (placeLaurentHom hE q huq (s0 ⟨i, by omega⟩)).coeff 0 := by
      simp only [r0, heqRaw ⟨i, by omega⟩, map_add, HahnSeries.coeff_add,
        hmul_zero_q _ (hqRaw _), zero_add]
      have hsmul : (placeLaurentHom hE q huq (shift i • fE)).coeff 0 = 0 := by
        rw [← placeCoeffLinear_apply, map_smul, placeCoeffLinear_apply, hfE_q0, smul_zero]
      rw [hsmul, add_zero]
    have h2 : (placeLaurentHom hE p hup (r0 ⟨i + 1, hi⟩)).coeff 0 =
        (placeLaurentHom hE p hup (s0 ⟨i + 1, hi⟩)).coeff 0 := by
      simp only [r0, heqRaw ⟨i + 1, hi⟩, map_add, HahnSeries.coeff_add,
        hmul_zero_p _ (hqRaw _), zero_add]
      have hsmul : (placeLaurentHom hE p hup (shift (i + 1) • fE)).coeff 0 = 0 := by
        rw [← placeCoeffLinear_apply, map_smul, placeCoeffLinear_apply, hfE_p0, smul_zero]
      rw [hsmul, add_zero]
    rw [h1, h2]
    exact hs0.2 i hi
  · dsimp only [q0, r0]
    rw [heqRaw i, Algebra.smul_def, mul_sub]
    ring

/-- The formal global section space `chainSectionSpace e g m` inside `Fin g → E⟦π⟧` for the
`A_{e-1}`-smoothed chain of `g` elliptic curves:
1. Every `πⁿ`-coefficient on component `i` has pole order `≤ d₀ m` at `O` and is regular away
   from `{O, p, q}` (and away from `p` on `i = 0`, away from `q` on `i = g - 1`).
2. Across every bridge `i : Fin (g - 1)`, the `q`-expansion on component `i` and the
   `p`-expansion on component `i + 1` glue via an element of `nodeSubring K e`. -/
noncomputable def chainSectionSpace {e : ℕ} (he : 1 ≤ e) (g : ℕ) (m : ℕ) :
    Submodule (PowerSeries K) (Fin g → PowerSeries E) where
  carrier :=
    { s | (∀ (i : Fin g) (n : ℕ) (P : Place K E),
          PowerSeries.coeff n (s i) ≠ 0 →
            (P = O →
              -((ellipticPoleDegree K * m : ℕ) : ℤ) ≤ P.ord (PowerSeries.coeff n (s i))) ∧
            (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
              0 ≤ P.ord (PowerSeries.coeff n (s i)))) ∧
      (∀ (i : ℕ) (hi : i + 1 < g),
          ∃ h : nodeSubring K e,
            nodeToLeft K he h =
              PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) ∧
            nodeToRight K he h =
              PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩)) }
  zero_mem' := by
    refine ⟨fun _ _ _ hne ↦ absurd (by simp) hne, fun _ _ ↦ ⟨0, by simp, by simp⟩⟩
  add_mem' := fun {a b} ha hb ↦ by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Pi.add_apply, map_add] at hne ⊢
      constructor
      · intro hPO
        by_cases ha0 : PowerSeries.coeff n (a i) = 0
        · rw [ha0, zero_add] at hne ⊢; exact (hb.1 i n P hne).1 hPO
        · by_cases hb0 : PowerSeries.coeff n (b i) = 0
          · rw [hb0, add_zero] at hne ⊢; exact (ha.1 i n P hne).1 hPO
          · exact le_trans (le_min ((ha.1 i n P ha0).1 hPO) ((hb.1 i n P hb0).1 hPO))
              (P.min_ord_le_ord_add hne)
      · intro hPO hp_ok hq_ok
        by_cases ha0 : PowerSeries.coeff n (a i) = 0
        · rw [ha0, zero_add] at hne ⊢; exact (hb.1 i n P hne).2 hPO hp_ok hq_ok
        · by_cases hb0 : PowerSeries.coeff n (b i) = 0
          · rw [hb0, add_zero] at hne ⊢; exact (ha.1 i n P hne).2 hPO hp_ok hq_ok
          · exact le_trans (le_min ((ha.1 i n P ha0).2 hPO hp_ok hq_ok)
              ((hb.1 i n P hb0).2 hPO hp_ok hq_ok)) (P.min_ord_le_ord_add hne)
    · obtain ⟨ha_h, haL, haR⟩ := ha.2 i hi
      obtain ⟨hb_h, hbL, hbR⟩ := hb.2 i hi
      exact ⟨ha_h + hb_h, by simp [map_add, haL, hbL], by simp [map_add, haR, hbR]⟩
  smul_mem' := fun c {a} ha ↦ by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · have hcoeff : PowerSeries.coeff n ((c • a) i) =
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            algebraMap K E (PowerSeries.coeff jj.1 c) * PowerSeries.coeff jj.2 (a i) := by
        change PowerSeries.coeff n (PowerSeries.map (algebraMap K E) c * a i) = _
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun jj _ ↦ by rw [PowerSeries.coeff_map]
      have hterm_ge : ∀ (B : ℤ),
          (∀ k : ℕ, PowerSeries.coeff k (a i) ≠ 0 →
            B ≤ P.ord (PowerSeries.coeff k (a i))) →
          B ≤ P.ord (PowerSeries.coeff n ((c • a) i)) := by
        intro B hB
        rw [hcoeff] at hne ⊢
        have hval : P.valuation (∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            algebraMap K E (PowerSeries.coeff jj.1 c) * PowerSeries.coeff jj.2 (a i)) ≤
            WithZero.exp (-B) := by
          refine P.valuation.map_sum_le fun jj _ ↦ ?_
          rw [map_mul]
          by_cases hc0 : PowerSeries.coeff jj.1 c = 0
          · simp [hc0]
          · by_cases ha0 : PowerSeries.coeff jj.2 (a i) = 0
            · simp [ha0]
            · rw [P.isTrivialOn.eq_one _ hc0, one_mul, P.valuation_eq_exp_neg_ord ha0]
              exact WithZero.exp_le_exp.mpr (by linarith [hB jj.2 ha0])
        rw [P.valuation_eq_exp_neg_ord hne] at hval
        have := WithZero.exp_le_exp.mp hval
        omega
      exact ⟨fun hPO ↦ hterm_ge _ fun k hk ↦ (ha.1 i k P hk).1 hPO,
        fun hPO hp_ok hq_ok ↦ hterm_ge _ fun k hk ↦ (ha.1 i k P hk).2 hPO hp_ok hq_ok⟩
    · obtain ⟨h, hL, hR⟩ := ha.2 i hi
      let cNode : nodeSubring K e :=
        ⟨PowerSeries.mk fun j ↦ PowerSeries.C (PowerSeries.coeff j c) * PowerSeries.X ^ j,
          fun a b hne ↦ by
            simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_X_pow] at hne
            by_cases hab : a = b
            · subst hab; simp
            · exfalso; simp [hab] at hne⟩
      have hcL : nodeToLeft K he cNode =
          PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
        ext j m
        rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_map]
        have halg : (algebraMap K (LaurentSeries K) (PowerSeries.coeff j c)).coeff m =
            if m = 0 then PowerSeries.coeff j c else 0 := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
          by_cases hm0 : m = 0
          · subst hm0; simp [HahnSeries.coeff_single_same]
          · simp [hm0, HahnSeries.coeff_single_of_ne hm0]
        rw [halg]
        by_cases hm : m = 0
        · subst hm; simp [cNode, PowerSeries.coeff_C_mul]
        · simp only [hm, ↓reduceIte]
          split_ifs with hnn
          · simp only [cNode, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_X_pow]
            have hne_j : ((e : ℤ) * m + (j : ℤ)).toNat ≠ j := by
              intro heq
              have hmul : (e : ℤ) * m = 0 := by omega
              exact hm ((mul_eq_zero.mp hmul).resolve_left (by omega))
            simp [hne_j]
          · rfl
      have hcR : nodeToRight K he cNode =
          PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
        have hswap : nodeSwap K e cNode = cNode := by
          apply Subtype.ext
          ext j i
          simp only [coeff_coeff_nodeSwap, cNode, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        change nodeToLeft K he (nodeSwap K e cNode) = _
        rw [hswap, hcL]
      refine ⟨cNode * h, ?_, ?_⟩
      · rw [map_mul, hcL, hL]
        change PowerSeries.map (algebraMap K (LaurentSeries K)) c *
            PowerSeries.map (placeLaurentHom hE q huq).toRingHom (a ⟨i, by omega⟩) =
          PowerSeries.map (placeLaurentHom hE q huq).toRingHom
            (PowerSeries.map (algebraMap K E) c * a ⟨i, by omega⟩)
        rw [map_mul]
        congr 1
        ext n
        simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      · rw [map_mul, hcR, hR]
        change PowerSeries.map (algebraMap K (LaurentSeries K)) c *
            PowerSeries.map (placeLaurentHom hE p hup).toRingHom (a ⟨i + 1, hi⟩) =
          PowerSeries.map (placeLaurentHom hE p hup).toRingHom
            (PowerSeries.map (algebraMap K E) c * a ⟨i + 1, hi⟩)
        rw [map_mul]
        congr 1
        ext n
        simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]

/-- Constant reduction `mod π` maps `chainSectionSpace e g m` into `chainSpecialSpace g m`. -/
theorem constantCoeff_mem_chainSpecialSpace {e : ℕ} (he : 1 ≤ e) {g m : ℕ}
    {s : Fin g → PowerSeries E}
    (hs : s ∈ chainSectionSpace hE O hup huq he g m) :
    (fun i ↦ PowerSeries.constantCoeff (s i)) ∈ chainSpecialSpace hE O hup huq g m := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only
    by_cases h0 : PowerSeries.constantCoeff (s i) = 0
    · rw [h0]; exact Submodule.zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord h0]
    intro P
    have hcoeff0 : PowerSeries.coeff 0 (s i) = PowerSeries.constantCoeff (s i) :=
      congrFun PowerSeries.coeff_zero_eq_constantCoeff (s i)
    have hne : PowerSeries.coeff 0 (s i) ≠ 0 := by rwa [hcoeff0]
    by_cases hPO : P = O
    · rw [hPO]
      simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
      have := (hs.1 i 0 O hne).1 rfl
      rw [hcoeff0] at this; omega
    · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPO, mul_zero, neg_zero]
      have hi_lt : i.1 < g := i.2
      by_cases hPp : P = p ∧ i.1 ≠ 0
      · rcases hPp with ⟨hPp', hi0⟩
        rw [hPp']
        obtain ⟨h, _, hR⟩ := hs.2 (i.1 - 1) (by omega)
        have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin g) = i := by ext; dsimp; omega
        rw [hidx] at hR
        refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE p hup h0 0 fun k hk ↦ ?_
        have hconst := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hR
        simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hconst
        rw [← hconst]
        exact nodeToRight_constantCoeff_neg K he h hk
      · by_cases hPq : P = q ∧ i.1 + 1 ≠ g
        · rcases hPq with ⟨hPq', hig⟩
          rw [hPq']
          obtain ⟨h, hL, _⟩ := hs.2 i.1 (by omega)
          refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE q huq h0 0 fun k hk ↦ ?_
          have hconst := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hL
          simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hconst
          rw [← hconst]
          exact nodeToLeft_constantCoeff_neg K he h hk
        · have hp_ok : i.1 = 0 ∨ P ≠ p := by
            by_cases h1 : i.1 = 0
            · exact Or.inl h1
            · exact Or.inr fun h2 ↦ hPp ⟨h2, h1⟩
          have hq_ok : i.1 + 1 = g ∨ P ≠ q := by
            by_cases h1 : i.1 + 1 = g
            · exact Or.inl h1
            · exact Or.inr fun h2 ↦ hPq ⟨h2, h1⟩
          have := (hs.1 i 0 P hne).2 hPO hp_ok hq_ok
          rwa [hcoeff0] at this
  · obtain ⟨h, hL, hR⟩ := hs.2 i hi
    have hmatch := nodeToLeft_constantCoeff_eq_nodeToRight K he h
    have hL0 := congrArg (PowerSeries.coeff 0) hL
    have hR0 := congrArg (PowerSeries.coeff 0) hR
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hL0 hR0
    rw [hL0, hR0] at hmatch
    exact hmatch

/-- **Formal `π`-adic lifting of special-fiber sections**: for every `e ≥ 1`, `g ≥ 1`,
`m ≥ 1`, every `s0 ∈ chainSpecialSpace g m` lifts to an element `s ∈ chainSectionSpace e g m`
with `constantCoeff (s i) = s0 i` for all `i : Fin g`. -/
theorem exists_chainSection_lift (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g m : ℕ} (hm : 1 ≤ m)
    {s0 : Fin g → E} (hs0 : s0 ∈ chainSpecialSpace hE O hup huq g m) :
    ∃ s ∈ chainSectionSpace hE O hup huq he g m,
      ∀ i : Fin g, PowerSeries.constantCoeff (s i) = s0 i := by
  let d0 := ellipticPoleDegree K
  have hd0 : 4 ≤ d0 := four_le_ellipticPoleDegree K
  have hdm : 4 ≤ d0 * m := by
    have := Nat.mul_le_mul hd0 hm; simpa using this
  let step : ∀ n : ℕ, (∀ j < n, Fin g → E) → Fin g → E := fun n prev i ↦
    if hn : n = 0 then s0 i
    else
      let qMax : ℕ := n / e
      let αp : Fin (qMax + 1) → K := fun k ↦
        if hk : k.1 = 0 then 0
        else if hi : 0 < i.1 then
          (placeLaurentHom hE q huq
            (prev (n - e * k.1) (by
              have hpos : 0 < e * k.1 := Nat.mul_pos (by omega) (by omega)
              omega) ⟨i.1 - 1, by omega⟩)).coeff (k.1 : ℤ)
        else 0
      let αq : Fin (qMax + 1) → K := fun k ↦
        if hk : k.1 = 0 then 0
        else if hi : i.1 + 1 < g then
          (placeLaurentHom hE p hup
            (prev (n - e * k.1) (by
              have hpos : 0 < e * k.1 := Nat.mul_pos (by omega) (by omega)
              omega) ⟨i.1 + 1, hi⟩)).coeff (k.1 : ℤ)
        else 0
      Classical.choose (exists_principal_part_lift_zero_const hE hgE hOp hOq hpq hup huq hdm
        qMax αp αq)
  let c : ℕ → Fin g → E := WellFounded.fix Nat.lt_wfRel.wf step
  have hc0 : c 0 = s0 := by
    change WellFounded.fix Nat.lt_wfRel.wf step 0 = s0
    rw [WellFounded.fix_eq]
    funext i; simp [step]
  have hc_succ : ∀ (n : ℕ) (hn : n ≠ 0) (i : Fin g),
      let qMax : ℕ := n / e
      let αp : Fin (qMax + 1) → K := fun k ↦
        if k.1 = 0 then 0
        else if hi : 0 < i.1 then
          (placeLaurentHom hE q huq (c (n - e * k.1) ⟨i.1 - 1, by omega⟩)).coeff (k.1 : ℤ)
        else 0
      let αq : Fin (qMax + 1) → K := fun k ↦
        if k.1 = 0 then 0
        else if hi : i.1 + 1 < g then
          (placeLaurentHom hE p hup (c (n - e * k.1) ⟨i.1 + 1, hi⟩)).coeff (k.1 : ℤ)
        else 0
      c n i ∈ riemannRochSpace
        (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O + (qMax : ℤ) • WeilDivisor.ofPoint p +
          (qMax : ℤ) • WeilDivisor.ofPoint q) ∧
      (∀ k : Fin (qMax + 1), (placeLaurentHom hE p hup (c n i)).coeff (-(k.1 : ℤ)) = αp k) ∧
      (∀ k : Fin (qMax + 1),
        (placeLaurentHom hE q huq (c n i)).coeff (-(k.1 : ℤ)) = αq k) := by
    intro n hn i
    have hspec := Classical.choose_spec (exists_principal_part_lift_zero_const hE hgE hOp hOq hpq
      hup huq hdm (n / e)
      (fun k : Fin (n / e + 1) ↦
        if k.1 = 0 then 0
        else if hi : 0 < i.1 then
          (placeLaurentHom hE q huq (c (n - e * k.1) ⟨i.1 - 1, by omega⟩)).coeff (k.1 : ℤ)
        else 0)
      (fun k : Fin (n / e + 1) ↦
        if k.1 = 0 then 0
        else if hi : i.1 + 1 < g then
          (placeLaurentHom hE p hup (c (n - e * k.1) ⟨i.1 + 1, hi⟩)).coeff (k.1 : ℤ)
        else 0))
    have hceq : c n i = Classical.choose (exists_principal_part_lift_zero_const hE hgE hOp hOq hpq
      hup huq hdm (n / e)
      (fun k : Fin (n / e + 1) ↦
        if k.1 = 0 then 0
        else if hi : 0 < i.1 then
          (placeLaurentHom hE q huq (c (n - e * k.1) ⟨i.1 - 1, by omega⟩)).coeff (k.1 : ℤ)
        else 0)
      (fun k : Fin (n / e + 1) ↦
        if k.1 = 0 then 0
        else if hi : i.1 + 1 < g then
          (placeLaurentHom hE p hup (c (n - e * k.1) ⟨i.1 + 1, hi⟩)).coeff (k.1 : ℤ)
        else 0)) := by
      have hfix := congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf step n) i
      change c n i = step n (fun j _ ↦ c j) i at hfix
      rw [hfix]
      simp only [step, hn, ↓reduceDIte]
    simpa only [← hceq] using hspec
  let s : Fin g → PowerSeries E := fun i ↦ PowerSeries.mk fun n ↦ c n i
  refine ⟨s, ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [s, PowerSeries.coeff_mk] at hne ⊢
    by_cases hn : n = 0
    · subst hn
      rw [hc0] at hne ⊢
      have hP := (mem_riemannRochSpace_iff_neg_le_ord hne).mp (hs0.1 i) P
      constructor
      · intro hPO; rw [hPO] at hP ⊢
        simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hP
        omega
      · intro hPO _ _
        simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPO, mul_zero] at hP
        omega
    · obtain ⟨hmem, hp_c, hq_c⟩ := hc_succ n hn i
      have hP := (mem_riemannRochSpace_iff_neg_le_ord hne).mp hmem P
      constructor
      · intro hPO; rw [hPO] at hP ⊢
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne hOp, WeilDivisor.coeff_ofPoint_of_ne hOq,
          mul_one, mul_zero, add_zero] at hP
        omega
      · intro hPO hp_ok hq_ok
        by_cases hPp : P = p
        · rw [hPp] at hP hp_ok ⊢
          have hi0 : i.1 = 0 := hp_ok.resolve_right (not_not.mpr rfl)
          refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE p hup hne 0 fun j hj ↦ ?_
          by_cases hjlt : j < -((n / e : ℕ) : ℤ)
          · have hDp : (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O +
                ((n / e : ℕ) : ℤ) • WeilDivisor.ofPoint p +
                ((n / e : ℕ) : ℤ) • WeilDivisor.ofPoint q).coeff p = (n / e : ℤ) := by
              simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
                WeilDivisor.coeff_ofPoint_of_ne hpq]
            rw [hDp] at hP
            exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hne (by omega)
          · push Not at hjlt
            have hk_lt : (-j).toNat < n / e + 1 := by omega
            have hk_eq : -(((-j).toNat : ℕ) : ℤ) = j := by omega
            have h0 := hp_c ⟨(-j).toNat, hk_lt⟩
            rw [hk_eq] at h0; rw [h0]; simp [hi0]
        · by_cases hPq : P = q
          · rw [hPq] at hP hq_ok ⊢
            have hig : i.1 + 1 = g := hq_ok.resolve_right (not_not.mpr rfl)
            refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE q huq hne 0 fun j hj ↦ ?_
            by_cases hjlt : j < -((n / e : ℕ) : ℤ)
            · have hDq : (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O +
                  ((n / e : ℕ) : ℤ) • WeilDivisor.ofPoint p +
                  ((n / e : ℕ) : ℤ) • WeilDivisor.ofPoint q).coeff q = (n / e : ℤ) := by
                simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
                  WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
              rw [hDq] at hP
              exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hne (by omega)
            · push Not at hjlt
              have hk_lt : (-j).toNat < n / e + 1 := by omega
              have hk_eq : -(((-j).toNat : ℕ) : ℤ) = j := by omega
              have h0 := hq_c ⟨(-j).toNat, hk_lt⟩
              rw [hk_eq] at h0; rw [h0]
              have hnot : ¬ (i.1 + 1 < g) := by omega
              simp [hnot]
          · simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
              WeilDivisor.coeff_ofPoint_of_ne hPO, WeilDivisor.coeff_ofPoint_of_ne hPp,
              WeilDivisor.coeff_ofPoint_of_ne hPq, mul_zero, add_zero] at hP
            omega
  · let hRaw : PowerSeries (PowerSeries K) :=
      PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
        if (e : ℤ) ∣ (a : ℤ) - (b : ℤ) then
          if b ≤ a then
            (placeLaurentHom hE q huq (c b ⟨i, by omega⟩)).coeff
              (((a : ℤ) - (b : ℤ)) / (e : ℤ))
          else
            (placeLaurentHom hE p hup (c a ⟨i + 1, hi⟩)).coeff
              (((b : ℤ) - (a : ℤ)) / (e : ℤ))
        else 0
    let h : nodeSubring K e := ⟨hRaw, fun a b hne ↦ by
      simp only [hRaw, PowerSeries.coeff_mk] at hne
      by_contra hndvd; simp [hndvd] at hne⟩
    refine ⟨h, ?_, ?_⟩
    · ext b k
      rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_map]
      simp only [s, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hnn : 0 ≤ (e : ℤ) * k + (b : ℤ)
      · simp only [hnn, ↓reduceIte, h, hRaw, PowerSeries.coeff_mk]
        set a : ℕ := ((e : ℤ) * k + (b : ℤ)).toNat
        have ha : (a : ℤ) = (e : ℤ) * k + (b : ℤ) := Int.toNat_of_nonneg hnn
        have hdvd : (e : ℤ) ∣ (a : ℤ) - (b : ℤ) := ⟨k, by linarith⟩
        have hdiv : ((a : ℤ) - (b : ℤ)) / (e : ℤ) = k := by
          have : (a : ℤ) - (b : ℤ) = (e : ℤ) * k := by linarith
          rw [this, Int.mul_ediv_cancel_left _ (by omega : (e : ℤ) ≠ 0)]
        simp only [hdvd, ↓reduceIte]
        by_cases hba : b ≤ a
        · simp only [hba, ↓reduceIte, hdiv]
        · simp only [hba, ↓reduceIte]
          have hb_ne : b ≠ 0 := by omega
          have hk_neg : k < 0 := by nlinarith
          set r : ℕ := (-k).toNat
          have hr : (r : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          have hr_pos : r ≠ 0 := by omega
          have her_le : e * r ≤ b := by
            have : (e : ℤ) * (r : ℤ) ≤ (b : ℤ) := by nlinarith
            exact_mod_cast this
          have ha_eq : a = b - e * r := by
            have : (a : ℤ) + (e : ℤ) * (r : ℤ) = (b : ℤ) := by nlinarith
            have : a + e * r = b := by exact_mod_cast this
            omega
          have hr_le : r ≤ b / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          have hq_spec := (hc_succ b hb_ne ⟨i, by omega⟩).2.2 ⟨r, by omega⟩
          have hneg_r : -(r : ℤ) = k := by omega
          rw [hneg_r] at hq_spec; rw [hq_spec]
          have hdiv' : ((b : ℤ) - (a : ℤ)) / (e : ℤ) = (r : ℤ) := by
            have : (b : ℤ) - (a : ℤ) = (e : ℤ) * (r : ℤ) := by nlinarith
            rw [this, Int.mul_ediv_cancel_left _ (by omega : (e : ℤ) ≠ 0)]
          rw [hdiv', ha_eq]
          simp [hr_pos, hi]
      · simp only [hnn, ↓reduceIte]; symm
        by_cases hc0_b : c b ⟨i, by omega⟩ = 0
        · simp [hc0_b]
        refine coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hc0_b ?_
        by_cases hb0 : b = 0
        · subst hb0; rw [hc0] at hc0_b ⊢
          have hq := (mem_riemannRochSpace_iff_neg_le_ord hc0_b).mp (hs0.1 ⟨i, by omega⟩) q
          simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
            mul_zero] at hq
          nlinarith
        · have hmem := (hc_succ b hb0 ⟨i, by omega⟩).1
          have hq := (mem_riemannRochSpace_iff_neg_le_ord hc0_b).mp hmem q
          have hDq : (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O +
              ((b / e : ℕ) : ℤ) • WeilDivisor.ofPoint p +
              ((b / e : ℕ) : ℤ) • WeilDivisor.ofPoint q).coeff q = (b / e : ℤ) := by
            simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOq.symm,
              WeilDivisor.coeff_ofPoint_of_ne hpq.symm]
          rw [hDq] at hq
          have hdiv_le : (e : ℤ) * ((b / e : ℕ) : ℤ) ≤ (b : ℤ) := by
            exact_mod_cast Nat.mul_div_le b e
          have hk_lt : k < -((b / e : ℕ) : ℤ) := by
            by_contra hge; push Not at hge
            have : (e : ℤ) * (-((b / e : ℕ) : ℤ)) ≤ (e : ℤ) * k :=
              mul_le_mul_of_nonneg_left hge (by omega)
            linarith
          omega
    · ext a k
      rw [coeff_coeff_nodeToRight, PowerSeries.coeff_map]
      simp only [s, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hnn : 0 ≤ (e : ℤ) * k + (a : ℤ)
      · simp only [hnn, ↓reduceIte, h, hRaw, PowerSeries.coeff_mk]
        set b : ℕ := ((e : ℤ) * k + (a : ℤ)).toNat
        have hb : (b : ℤ) = (e : ℤ) * k + (a : ℤ) := Int.toNat_of_nonneg hnn
        have hdvd : (e : ℤ) ∣ (a : ℤ) - (b : ℤ) := ⟨-k, by linarith⟩
        have hdiv : ((b : ℤ) - (a : ℤ)) / (e : ℤ) = k := by
          have : (b : ℤ) - (a : ℤ) = (e : ℤ) * k := by linarith
          rw [this, Int.mul_ediv_cancel_left _ (by omega : (e : ℤ) ≠ 0)]
        simp only [hdvd, ↓reduceIte]
        by_cases hba : b ≤ a
        · simp only [hba, ↓reduceIte]
          by_cases hab_eq : b = a
          · have hk0 : k = 0 := by
              have : (e : ℤ) * k = 0 := by omega
              exact (mul_eq_zero.mp this).resolve_left (by omega)
            rw [hab_eq, hk0]
            simp only [sub_self, Int.zero_ediv]
            by_cases ha0 : a = 0
            · subst ha0; rw [hc0]; exact hs0.2 i hi
            · have hq0 := (hc_succ a ha0 ⟨i, by omega⟩).2.2 0
              have hp0 := (hc_succ a ha0 ⟨i + 1, hi⟩).2.1 0
              simpa using hq0.trans hp0.symm
          · have ha_ne : a ≠ 0 := by omega
            have hblt : b < a := lt_of_le_of_ne hba hab_eq
            have hk_neg : k < 0 := by nlinarith
            set r : ℕ := (-k).toNat
            have hr : (r : ℤ) = -k := Int.toNat_of_nonneg (by omega)
            have hr_pos : r ≠ 0 := by omega
            have her_le : e * r ≤ a := by
              have : (e : ℤ) * (r : ℤ) ≤ (a : ℤ) := by nlinarith
              exact_mod_cast this
            have hb_eq : b = a - e * r := by
              have : (b : ℤ) + (e : ℤ) * (r : ℤ) = (a : ℤ) := by nlinarith
              have : b + e * r = a := by exact_mod_cast this
              omega
            have hr_le : r ≤ a / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            have hp_spec := (hc_succ a ha_ne ⟨i + 1, hi⟩).2.1 ⟨r, by omega⟩
            have hneg_r : -(r : ℤ) = k := by omega
            rw [hneg_r] at hp_spec; rw [hp_spec]
            have hdiv' : ((a : ℤ) - (b : ℤ)) / (e : ℤ) = (r : ℤ) := by
              have : (a : ℤ) - (b : ℤ) = (e : ℤ) * (r : ℤ) := by nlinarith
              rw [this, Int.mul_ediv_cancel_left _ (by omega : (e : ℤ) ≠ 0)]
            rw [hdiv', hb_eq]
            simp [hr_pos]
        · simp only [hba, ↓reduceIte, hdiv]
      · simp only [hnn, ↓reduceIte]; symm
        by_cases hc0_a : c a ⟨i + 1, hi⟩ = 0
        · simp [hc0_a]
        refine coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hc0_a ?_
        by_cases ha0 : a = 0
        · subst ha0; rw [hc0] at hc0_a ⊢
          have hp := (mem_riemannRochSpace_iff_neg_le_ord hc0_a).mp (hs0.1 ⟨i + 1, hi⟩) p
          simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
            mul_zero] at hp
          nlinarith
        · have hmem := (hc_succ a ha0 ⟨i + 1, hi⟩).1
          have hp := (mem_riemannRochSpace_iff_neg_le_ord hc0_a).mp hmem p
          have hDp : (((d0 * m : ℕ) : ℤ) • WeilDivisor.ofPoint O +
              ((a / e : ℕ) : ℤ) • WeilDivisor.ofPoint p +
              ((a / e : ℕ) : ℤ) • WeilDivisor.ofPoint q).coeff p = (a / e : ℤ) := by
            simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hOp.symm,
              WeilDivisor.coeff_ofPoint_of_ne hpq]
          rw [hDp] at hp
          have hdiv_le : (e : ℤ) * ((a / e : ℕ) : ℤ) ≤ (a : ℤ) := by
            exact_mod_cast Nat.mul_div_le a e
          have hk_lt : k < -((a / e : ℕ) : ℤ) := by
            by_contra hge; push Not at hge
            have : (e : ℤ) * (-((a / e : ℕ) : ℤ)) ≤ (e : ℤ) * k :=
              mul_le_mul_of_nonneg_left hge (by omega)
            linarith
          omega
  · simp [s, hc0]

/-- Multiplication of formal sections: `chainSectionSpace e g m₁ * chainSectionSpace e g m₂ ⊆
chainSectionSpace e g (m₁ + m₂)`. -/
theorem mul_mem_chainSectionSpace {e : ℕ} (he : 1 ≤ e) {g m₁ m₂ : ℕ}
    {a b : Fin g → PowerSeries E}
    (ha : a ∈ chainSectionSpace hE O hup huq he g m₁)
    (hb : b ∈ chainSectionSpace hE O hup huq he g m₂) :
    a * b ∈ chainSectionSpace hE O hup huq he g (m₁ + m₂) := by
  refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Pi.mul_apply, PowerSeries.coeff_mul] at hne ⊢
    have hterm_ge : ∀ (B₁ B₂ : ℤ),
        (∀ k, PowerSeries.coeff k (a i) ≠ 0 → B₁ ≤ P.ord (PowerSeries.coeff k (a i))) →
        (∀ k, PowerSeries.coeff k (b i) ≠ 0 → B₂ ≤ P.ord (PowerSeries.coeff k (b i))) →
        B₁ + B₂ ≤ P.ord (∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 (a i) * PowerSeries.coeff jj.2 (b i)) := by
      intro B₁ B₂ hB₁ hB₂
      have hval : P.valuation (∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 (a i) * PowerSeries.coeff jj.2 (b i)) ≤
          WithZero.exp (-(B₁ + B₂)) := by
        refine P.valuation.map_sum_le fun jj _ ↦ ?_
        rw [map_mul]
        by_cases ha0 : PowerSeries.coeff jj.1 (a i) = 0
        · simp [ha0]
        · by_cases hb0 : PowerSeries.coeff jj.2 (b i) = 0
          · simp [hb0]
          · rw [P.valuation_eq_exp_neg_ord ha0, P.valuation_eq_exp_neg_ord hb0,
              ← WithZero.exp_add]
            exact WithZero.exp_le_exp.mpr (by linarith [hB₁ jj.1 ha0, hB₂ jj.2 hb0])
      rw [P.valuation_eq_exp_neg_ord hne] at hval
      have := WithZero.exp_le_exp.mp hval
      omega
    constructor
    · intro hPO
      have h := hterm_ge (-((ellipticPoleDegree K * m₁ : ℕ) : ℤ))
        (-((ellipticPoleDegree K * m₂ : ℕ) : ℤ))
        (fun k hk ↦ (ha.1 i k P hk).1 hPO) (fun k hk ↦ (hb.1 i k P hk).1 hPO)
      push_cast at h ⊢
      linarith
    · intro hPO hp_ok hq_ok
      have h := hterm_ge 0 0
        (fun k hk ↦ (ha.1 i k P hk).2 hPO hp_ok hq_ok)
        (fun k hk ↦ (hb.1 i k P hk).2 hPO hp_ok hq_ok)
      simpa using h
  · obtain ⟨ha_h, haL, haR⟩ := ha.2 i hi
    obtain ⟨hb_h, hbL, hbR⟩ := hb.2 i hi
    exact ⟨ha_h * hb_h, by simp [map_mul, haL, hbL], by simp [map_mul, haR, hbR]⟩

/-- Monotonicity in `m` for `chainSectionSpace`. -/
theorem chainSectionSpace_mono {e : ℕ} (he : 1 ≤ e) {g m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    chainSectionSpace hE O hup huq he g m₁ ≤
      chainSectionSpace hE O hup huq he g m₂ := by
  intro s hs
  refine ⟨fun i n P hne ↦ ⟨fun hPO ↦ ?_, (hs.1 i n P hne).2⟩, hs.2⟩
  have h1 := (hs.1 i n P hne).1 hPO
  have hle : ellipticPoleDegree K * m₁ ≤ ellipticPoleDegree K * m₂ :=
    Nat.mul_le_mul_left _ hm
  omega

/-- Division by `π` preserves `chainSectionSpace`: if `s ∈ chainSectionSpace e g m` has zero
constant term on every component, then `s = π • s'` for a unique
`s' ∈ chainSectionSpace e g m`. -/
theorem exists_shift_of_constantCoeff_eq_zero {e : ℕ} (he : 1 ≤ e) {g m : ℕ}
    {s : Fin g → PowerSeries E}
    (hs : s ∈ chainSectionSpace hE O hup huq he g m)
    (h0 : ∀ i : Fin g, PowerSeries.constantCoeff (s i) = 0) :
    ∃ s' ∈ chainSectionSpace hE O hup huq he g m,
      s = (PowerSeries.X : PowerSeries K) • s' := by
  let s' : Fin g → PowerSeries E := fun i ↦
    PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (s i)
  have hs_eq : s = (PowerSeries.X : PowerSeries K) • s' := by
    ext i n
    change PowerSeries.coeff n (s i) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap K E) PowerSeries.X * s' i)
    rw [PowerSeries.map_X, mul_comm PowerSeries.X]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h0 i, map_mul, PowerSeries.constantCoeff_X,
        mul_zero]
    | succ k =>
      rw [PowerSeries.coeff_succ_mul_X]; simp [s']
  refine ⟨s', ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩, hs_eq⟩
  · simp only [s', PowerSeries.coeff_mk] at hne ⊢
    exact hs.1 i (n + 1) P hne
  · obtain ⟨h, hL, hR⟩ := hs.2 i hi
    have h_col0 : ∀ a : ℕ, PowerSeries.coeff a (PowerSeries.coeff 0 h.1) = 0 := by
      intro a; by_contra hne
      have hdvd := h.2 a 0 hne
      let k : ℤ := (a : ℤ) / (e : ℤ)
      have hk : (e : ℤ) * k + ((0 : ℕ) : ℤ) = (a : ℤ) := by
        simp only [Nat.cast_zero, add_zero]
        exact Int.mul_ediv_cancel' (by simpa using hdvd)
      have h0L := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hL
      rw [coeff_coeff_nodeToLeft, hk, PowerSeries.coeff_map] at h0L
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, h0 ⟨i, by omega⟩, map_zero,
        HahnSeries.coeff_zero, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h0L
      exact hne (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0L)
    have h_row0 : ∀ b : ℕ, PowerSeries.coeff 0 (PowerSeries.coeff b h.1) = 0 := by
      intro b; by_contra hne
      have hdvd := h.2 0 b hne
      let k : ℤ := (b : ℤ) / (e : ℤ)
      have hk : (e : ℤ) * k + ((0 : ℕ) : ℤ) = (b : ℤ) := by
        simp only [Nat.cast_zero, add_zero]
        have hdvd' : (e : ℤ) ∣ (b : ℤ) := by
          have : (e : ℤ) ∣ -((0 : ℤ) - (b : ℤ)) := dvd_neg.mpr (by simpa using hdvd)
          simpa using this
        exact Int.mul_ediv_cancel' hdvd'
      have h0R := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hR
      rw [coeff_coeff_nodeToRight, hk, PowerSeries.coeff_map] at h0R
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, h0 ⟨i + 1, hi⟩, map_zero,
        HahnSeries.coeff_zero, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at h0R
      exact hne (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0R)
    let h' : nodeSubring K e :=
      ⟨PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
          PowerSeries.coeff (a + 1) (PowerSeries.coeff (b + 1) h.1),
        fun a b hne ↦ by
          simp only [PowerSeries.coeff_mk] at hne
          have := h.2 (a + 1) (b + 1) hne
          have hdiff :
              ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
          rwa [hdiff] at this⟩
    have hh_eq : h = nodePi K e * h' := by
      apply Subtype.ext; ext b a
      change PowerSeries.coeff a (PowerSeries.coeff b h.1) =
        PowerSeries.coeff a (PowerSeries.coeff b
          ((PowerSeries.C PowerSeries.X * PowerSeries.X) * h'.1))
      cases b with
      | zero => rw [h_col0 a]; simp [mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ b' =>
        have hX : PowerSeries.X * h'.1 = h'.1 * PowerSeries.X := mul_comm _ _
        rw [mul_assoc, PowerSeries.coeff_C_mul, hX, PowerSeries.coeff_succ_mul_X]
        cases a with
        | zero => rw [h_row0 (b' + 1)]; simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ a' => rw [mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X]; simp [h']
    have hPiL : nodeToLeft K he (nodePi K e) = PowerSeries.X := by
      have hPi_val : (nodePi K e).1 = PowerSeries.C PowerSeries.X * PowerSeries.X := rfl
      ext j m
      rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_X, hPi_val]
      cases j with
      | zero => simp
      | succ n =>
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte, HahnSeries.coeff_one]
          by_cases hm : m = 0
          · subst hm; simp [PowerSeries.coeff_succ_mul_X]
          · simp only [hm, ↓reduceIte]
            split_ifs with hnn
            · simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, ↓reduceIte,
                PowerSeries.coeff_X]
              have hne1 : ((e : ℤ) * m + 1).toNat ≠ 1 := by
                intro heq
                have hmul : (e : ℤ) * m = 0 := by omega
                exact hm ((mul_eq_zero.mp hmul).resolve_left (by omega))
              simp [hne1]
            · rfl
        · have hne1 : n + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte, HahnSeries.coeff_zero]
          split_ifs with hnn
          · simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, hn]
          · rfl
    have hPiR : nodeToRight K he (nodePi K e) = PowerSeries.X := by
      have hswap : nodeSwap K e (nodePi K e) = nodePi K e := by
        apply Subtype.ext; ext b a
        rw [coeff_coeff_nodeSwap]
        change PowerSeries.coeff b
            (PowerSeries.coeff a (PowerSeries.C PowerSeries.X * PowerSeries.X)) =
          PowerSeries.coeff a
            (PowerSeries.coeff b (PowerSeries.C PowerSeries.X * PowerSeries.X))
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          PowerSeries.coeff_X]
        rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [PowerSeries.coeff_X]
      change nodeToLeft K he (nodeSwap K e (nodePi K e)) = _
      rw [hswap, hPiL]
    refine ⟨h', ?_, ?_⟩
    · have hL' : PowerSeries.X * nodeToLeft K he h' =
          PowerSeries.X * PowerSeries.map (placeLaurentHom hE q huq).toRingHom
            (s' ⟨i, by omega⟩) := by
        calc PowerSeries.X * nodeToLeft K he h'
            = nodeToLeft K he (nodePi K e * h') := by rw [map_mul, hPiL]
          _ = nodeToLeft K he h := by rw [← hh_eq]
          _ = PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) := hL
          _ = PowerSeries.map (placeLaurentHom hE q huq).toRingHom
                (PowerSeries.X * s' ⟨i, by omega⟩) := by
              congr 1
              have h1 := congrFun hs_eq ⟨i, by omega⟩
              change s ⟨i, by omega⟩ = PowerSeries.map (algebraMap K E) PowerSeries.X *
                s' ⟨i, by omega⟩ at h1
              rwa [PowerSeries.map_X] at h1
          _ = PowerSeries.X * PowerSeries.map (placeLaurentHom hE q huq).toRingHom
                (s' ⟨i, by omega⟩) := by rw [map_mul, PowerSeries.map_X]
      exact mul_left_cancel₀ PowerSeries.X_ne_zero hL'
    · have hR' : PowerSeries.X * nodeToRight K he h' =
          PowerSeries.X * PowerSeries.map (placeLaurentHom hE p hup).toRingHom
            (s' ⟨i + 1, hi⟩) := by
        calc PowerSeries.X * nodeToRight K he h'
            = nodeToRight K he (nodePi K e * h') := by rw [map_mul, hPiR]
          _ = nodeToRight K he h := by rw [← hh_eq]
          _ = PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩) := hR
          _ = PowerSeries.map (placeLaurentHom hE p hup).toRingHom
                (PowerSeries.X * s' ⟨i + 1, hi⟩) := by
              congr 1
              have h1 := congrFun hs_eq ⟨i + 1, hi⟩
              change s ⟨i + 1, hi⟩ = PowerSeries.map (algebraMap K E) PowerSeries.X *
                s' ⟨i + 1, hi⟩ at h1
              rwa [PowerSeries.map_X] at h1
          _ = PowerSeries.X * PowerSeries.map (placeLaurentHom hE p hup).toRingHom
                (s' ⟨i + 1, hi⟩) := by rw [map_mul, PowerSeries.map_X]
      exact mul_left_cancel₀ PowerSeries.X_ne_zero hR'

/-- **Formal `m ≥ 3` decomposition**: if `xChain ∈ chainSectionSpace e g 1` lifts the base
function `fun _ ↦ fE` (with `O.ord fE = -d₀`, `p.ord fE ≥ 1`, `q.ord fE ≥ 1`), then for
every `m ≥ 3`, every `s ∈ chainSectionSpace e g m` decomposes as `s = xChain * q + r` with
`q ∈ chainSectionSpace e g (m - 1)` and `r ∈ chainSectionSpace e g 2`. -/
theorem chainSectionSpace_decomp (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {e : ℕ} (he : 1 ≤ e) {g m : ℕ} (hm : 3 ≤ m)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    {s : Fin g → PowerSeries E}
    (hs : s ∈ chainSectionSpace hE O hup huq he g m) :
    ∃ q ∈ chainSectionSpace hE O hup huq he g (m - 1),
    ∃ r ∈ chainSectionSpace hE O hup huq he g 2,
      s = xChain * q + r := by
  have hstep : ∀ u ∈ chainSectionSpace hE O hup huq he g m,
      ∃ (qU rU uNext : Fin g → PowerSeries E),
        qU ∈ chainSectionSpace hE O hup huq he g (m - 1) ∧
        rU ∈ chainSectionSpace hE O hup huq he g 2 ∧
        uNext ∈ chainSectionSpace hE O hup huq he g m ∧
        u = xChain * qU + rU + (PowerSeries.X : PowerSeries K) • uNext := by
    intro u hu
    have hu0 := constantCoeff_mem_chainSpecialSpace hE O hup huq he hu
    obtain ⟨q0, hq0, r0, hr0, hdecomp0⟩ :=
      chainSpecialSpace_decomp hE O hup huq hgE hfE_mem hfE_ord hfE_p hfE_q hm hu0
    obtain ⟨qU, hqU_mem, hqU_c⟩ :=
      exists_chainSection_lift hE O hup huq hgE hOp hOq hpq he (by omega : 1 ≤ m - 1) hq0
    obtain ⟨rU, hrU_mem, hrU_c⟩ :=
      exists_chainSection_lift hE O hup huq hgE hOp hOq hpq he (by omega : 1 ≤ 2) hr0
    have hxq_mem : xChain * qU ∈ chainSectionSpace hE O hup huq he g m := by
      have h1 := mul_mem_chainSectionSpace hE O hup huq he hx_mem hqU_mem
      have hm_eq : 1 + (m - 1) = m := by omega
      rwa [hm_eq] at h1
    have hrU_big : rU ∈ chainSectionSpace hE O hup huq he g m :=
      chainSectionSpace_mono hE O hup huq he (by omega : 2 ≤ m) hrU_mem
    let diff := u - (xChain * qU + rU)
    have hdiff_mem : diff ∈ chainSectionSpace hE O hup huq he g m :=
      Submodule.sub_mem _ hu (Submodule.add_mem _ hxq_mem hrU_big)
    have hdiff_0 : ∀ i : Fin g, PowerSeries.constantCoeff (diff i) = 0 := fun i ↦ by
      simp only [diff, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, map_sub, map_add, map_mul,
        hx_const i, hqU_c i, hrU_c i]
      rw [hdecomp0 i, sub_self]
    obtain ⟨uNext, huNext_mem, hdiff_eq⟩ :=
      exists_shift_of_constantCoeff_eq_zero hE O hup huq he hdiff_mem hdiff_0
    refine ⟨qU, rU, uNext, hqU_mem, hrU_mem, huNext_mem, ?_⟩
    calc u = xChain * qU + rU + diff := by dsimp [diff]; abel
      _ = xChain * qU + rU + (PowerSeries.X : PowerSeries K) • uNext := by rw [hdiff_eq]
  let iter : ℕ → { u : Fin g → PowerSeries E //
      u ∈ chainSectionSpace hE O hup huq he g m } :=
    Nat.rec ⟨s, hs⟩ fun _ cur ↦
      ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep cur.1 cur.2))),
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep cur.1 cur.2)))).2.2.1⟩
  let qSeq : ℕ → Fin g → PowerSeries E := fun n ↦
    Classical.choose (hstep (iter n).1 (iter n).2)
  let rSeq : ℕ → Fin g → PowerSeries E := fun n ↦
    Classical.choose (Classical.choose_spec (hstep (iter n).1 (iter n).2))
  have hqSeq_mem : ∀ n, qSeq n ∈ chainSectionSpace hE O hup huq he g (m - 1) := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep (iter n).1 (iter n).2)))).1
  have hrSeq_mem : ∀ n, rSeq n ∈ chainSectionSpace hE O hup huq he g 2 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep (iter n).1 (iter n).2)))).2.1
  have hiter_eq : ∀ n, (iter n).1 =
      xChain * qSeq n + rSeq n + (PowerSeries.X : PowerSeries K) • (iter (n + 1)).1 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep (iter n).1 (iter n).2)))).2.2.2
  let qSum : Fin g → PowerSeries E := fun i ↦
    PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (qSeq k i)
  let rSum : Fin g → PowerSeries E := fun i ↦
    PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (rSeq k i)
  have hsum_mem : ∀ (M : ℕ) (w : ℕ → Fin g → PowerSeries E),
      (∀ k, w k ∈ chainSectionSpace hE O hup huq he g M) →
      (fun i ↦ PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (w k i)) ∈
        chainSectionSpace hE O hup huq he g M := by
    intro M w hw
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [PowerSeries.coeff_mk] at hne ⊢
      have hterm_ge : ∀ (B : ℤ),
          (∀ k l, PowerSeries.coeff l (w k i) ≠ 0 →
            B ≤ P.ord (PowerSeries.coeff l (w k i))) →
          B ≤ P.ord (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (w k i)) := by
        intro B hB
        have hval : P.valuation
            (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (w k i)) ≤
            WithZero.exp (-B) := by
          refine P.valuation.map_sum_le fun k _ ↦ ?_
          by_cases hk0 : PowerSeries.coeff (n - k) (w k i) = 0
          · simp [hk0]
          · rw [P.valuation_eq_exp_neg_ord hk0]
            exact WithZero.exp_le_exp.mpr (by linarith [hB k (n - k) hk0])
        rw [P.valuation_eq_exp_neg_ord hne] at hval
        have := WithZero.exp_le_exp.mp hval
        omega
      exact ⟨fun hPO ↦ hterm_ge _ fun k l hl ↦ ((hw k).1 i l P hl).1 hPO,
        fun hPO hp_ok hq_ok ↦ hterm_ge _ fun k l hl ↦ ((hw k).1 i l P hl).2 hPO hp_ok hq_ok⟩
    · let hSeq : ℕ → nodeSubring K e := fun k ↦ Classical.choose ((hw k).2 i hi)
      have hSeqL : ∀ k, nodeToLeft K he (hSeq k) =
          PowerSeries.map (placeLaurentHom hE q huq).toRingHom (w k ⟨i, by omega⟩) := fun k ↦
        (Classical.choose_spec ((hw k).2 i hi)).1
      have hSeqR : ∀ k, nodeToRight K he (hSeq k) =
          PowerSeries.map (placeLaurentHom hE p hup).toRingHom (w k ⟨i + 1, hi⟩) := fun k ↦
        (Classical.choose_spec ((hw k).2 i hi)).2
      let hTot : nodeSubring K e :=
        ⟨PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
            ∑ k ∈ Finset.range (min a b + 1),
              PowerSeries.coeff (a - k) (PowerSeries.coeff (b - k) (hSeq k).1),
          fun a b hne ↦ by
            simp only [PowerSeries.coeff_mk] at hne
            obtain ⟨k, hk, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hle : k ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hd := (hSeq k).2 (a - k) (b - k) hterm
            have hdiff : ((a - k : ℕ) : ℤ) - ((b - k : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
              have h1 : k ≤ a := le_trans hle (min_le_left _ _)
              have h2 : k ≤ b := le_trans hle (min_le_right _ _)
              omega
            rwa [hdiff] at hd⟩
      refine ⟨hTot, ?_, ?_⟩
      · ext b l
        rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_map]
        simp only [PowerSeries.coeff_mk, map_sum, HahnSeries.coeff_sum]
        have hterm : ∀ k ∈ Finset.range (b + 1),
            ((placeLaurentHom hE q huq).toRingHom
              (PowerSeries.coeff (b - k) (w k ⟨i, by omega⟩))).coeff l =
              if 0 ≤ (e : ℤ) * l + (b : ℤ) ∧ k ≤ ((e : ℤ) * l + (b : ℤ)).toNat then
                PowerSeries.coeff (((e : ℤ) * l + (b : ℤ)).toNat - k)
                  (PowerSeries.coeff (b - k) (hSeq k).1)
              else 0 := by
          intro k hk
          have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := congrArg (fun f ↦ (PowerSeries.coeff (b - k) f).coeff l) (hSeqL k)
          rw [coeff_coeff_nodeToLeft, PowerSeries.coeff_map] at h1
          rw [← h1]
          by_cases hcond : 0 ≤ (e : ℤ) * l + ((b - k : ℕ) : ℤ)
          · have hcond2 : 0 ≤ (e : ℤ) * l + (b : ℤ) ∧
                k ≤ ((e : ℤ) * l + (b : ℤ)).toNat := by
              constructor <;> omega
            have heq_idx : ((e : ℤ) * l + ((b - k : ℕ) : ℤ)).toNat =
                ((e : ℤ) * l + (b : ℤ)).toNat - k := by omega
            simp [hcond, hcond2, heq_idx]
          · have hcond2 : ¬ (0 ≤ (e : ℤ) * l + (b : ℤ) ∧
                k ≤ ((e : ℤ) * l + (b : ℤ)).toNat) := by omega
            simp [hcond, hcond2]
        rw [Finset.sum_congr rfl hterm]
        split_ifs with hnn
        · simp only [hTot, PowerSeries.coeff_mk, hnn, true_and]
          set a : ℕ := ((e : ℤ) * l + (b : ℤ)).toNat
          rw [← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · symm; exact Finset.sum_eq_zero fun k _ ↦ by simp [hnn]
      · ext a l
        rw [coeff_coeff_nodeToRight, PowerSeries.coeff_map]
        simp only [PowerSeries.coeff_mk, map_sum, HahnSeries.coeff_sum]
        have hterm : ∀ k ∈ Finset.range (a + 1),
            ((placeLaurentHom hE p hup).toRingHom
              (PowerSeries.coeff (a - k) (w k ⟨i + 1, hi⟩))).coeff l =
              if 0 ≤ (e : ℤ) * l + (a : ℤ) ∧ k ≤ ((e : ℤ) * l + (a : ℤ)).toNat then
                PowerSeries.coeff (a - k)
                  (PowerSeries.coeff (((e : ℤ) * l + (a : ℤ)).toNat - k) (hSeq k).1)
              else 0 := by
          intro k hk
          have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := congrArg (fun f ↦ (PowerSeries.coeff (a - k) f).coeff l) (hSeqR k)
          rw [coeff_coeff_nodeToRight, PowerSeries.coeff_map] at h1
          rw [← h1]
          by_cases hcond : 0 ≤ (e : ℤ) * l + ((a - k : ℕ) : ℤ)
          · have hcond2 : 0 ≤ (e : ℤ) * l + (a : ℤ) ∧
                k ≤ ((e : ℤ) * l + (a : ℤ)).toNat := by
              constructor <;> omega
            have heq_idx : ((e : ℤ) * l + ((a - k : ℕ) : ℤ)).toNat =
                ((e : ℤ) * l + (a : ℤ)).toNat - k := by omega
            simp [hcond, hcond2, heq_idx]
          · have hcond2 : ¬ (0 ≤ (e : ℤ) * l + (a : ℤ) ∧
                k ≤ ((e : ℤ) * l + (a : ℤ)).toNat) := by omega
            simp [hcond, hcond2]
        rw [Finset.sum_congr rfl hterm]
        split_ifs with hnn
        · simp only [hTot, PowerSeries.coeff_mk, hnn, true_and]
          set b : ℕ := ((e : ℤ) * l + (a : ℤ)).toNat
          rw [← Finset.sum_filter]
          congr 1; ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · symm; exact Finset.sum_eq_zero fun k _ ↦ by simp [hnn]
  refine ⟨qSum, hsum_mem (m - 1) qSeq hqSeq_mem, rSum, hsum_mem 2 rSeq hrSeq_mem, ?_⟩
  have htelesc : ∀ (N : ℕ) (i : Fin g),
      (iter 0).1 i =
        xChain i * (∑ k ∈ Finset.range N, (PowerSeries.X : PowerSeries E) ^ k * qSeq k i) +
        (∑ k ∈ Finset.range N, (PowerSeries.X : PowerSeries E) ^ k * rSeq k i) +
        (PowerSeries.X : PowerSeries E) ^ N * (iter N).1 i := by
    intro N i
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hN := congrFun (hiter_eq N) i
      change (iter N).1 i =
        xChain i * qSeq N i + rSeq N i +
          PowerSeries.map (algebraMap K E) PowerSeries.X * (iter (N + 1)).1 i at hN
      rw [PowerSeries.map_X] at hN
      rw [hN]
      ring
  ext i n
  have htel := congrArg (PowerSeries.coeff n) (htelesc (n + 1) i)
  have hrem0 : PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries E) ^ (n + 1) * (iter (n + 1)).1 i) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have htrunc_q : PowerSeries.coeff n
      (xChain i * ∑ k ∈ Finset.range (n + 1), (PowerSeries.X : PowerSeries E) ^ k * qSeq k i) =
      PowerSeries.coeff n (xChain i * qSum i) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    congr 1
    rw [map_sum]
    simp only [qSum, PowerSeries.coeff_mk]
    have hsub : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff jj.2 ((PowerSeries.X : PowerSeries E) ^ k * qSeq k i) =
          if k ≤ jj.2 then PowerSeries.coeff (jj.2 - k) (qSeq k i) else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_X_pow_mul']
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have htrunc_r : PowerSeries.coeff n
      (∑ k ∈ Finset.range (n + 1), (PowerSeries.X : PowerSeries E) ^ k * rSeq k i) =
      PowerSeries.coeff n (rSum i) := by
    rw [map_sum]
    simp only [rSum, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [PowerSeries.coeff_X_pow_mul', hkn]
  change PowerSeries.coeff n ((iter 0).1 i) = PowerSeries.coeff n (xChain i * qSum i + rSum i)
  rw [htel, map_add, map_add, hrem0, add_zero, htrunc_q, htrunc_r, map_add]

end ChainSections

end AlgebraicGeometry
