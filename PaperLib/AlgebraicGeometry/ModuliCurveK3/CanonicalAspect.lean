module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainBasis
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Canonical Aspect Rigidity on an Elliptic Chain

Given an `EllipticChainSpec` of genus `g ≥ 1` with non-torsion gluing difference `p - q` on `E`,
this file proves:
* `AlgebraicGeometry.EllipticChainSpec.ord_sum_eq_inf_of_place_adapted` and
  `AlgebraicGeometry.EllipticChainSpec.sum_ord_le_of_place_adapted`: order-spectrum invariance and
  extremality of place-adapted bases on `E`.
* `AlgebraicGeometry.EllipticChainSpec.isIntegrallyClosedIn`: `K⸨T⸩` is integrally closed in `F`.
* `AlgebraicGeometry.EllipticChainSpec.canonical_aspect_linearEquiv`: every canonical divisor `K'`
  of `F` has `i`-th aspect divisor linearly equivalent on `E` to `2i • p + (2g - 2 - 2i) • q`.
-/

@[expose] public section

namespace AlgebraicGeometry

open TauCeti TauCeti.AlgebraicGeometry

namespace EllipticChainSpec

universe u

section OrderSpectrum

variable {K : Type u} [Field K] [IsAlgClosed K]
variable {E : Type u} [Field E] [Algebra K E]

omit [IsAlgClosed K] in
/-- Strong triangle inequality for finite sums at a place `P`: if every term `f a` is either `0`
or has `P.ord (f a) ≥ m`, and `∑ a ∈ s, f a ≠ 0`, then `m ≤ P.ord (∑ a ∈ s, f a)`. -/
theorem le_ord_finset_sum {ι : Type*} (P : Place K E) {s : Finset ι} {f : ι → E} {m : ℤ}
    (hf : ∀ a ∈ s, f a ≠ 0 → m ≤ P.ord (f a)) (hne : ∑ a ∈ s, f a ≠ 0) :
    m ≤ P.ord (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases hfa : f a = 0
    · rw [hfa, zero_add] at hne ⊢
      exact ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) hne
    · by_cases hs : ∑ b ∈ s, f b = 0
      · rw [hs, add_zero]; exact hf a (Finset.mem_insert_self a s) hfa
      · have h1 : m ≤ P.ord (f a) := hf a (Finset.mem_insert_self a s) hfa
        have h2 : m ≤ P.ord (∑ b ∈ s, f b) :=
          ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) hs
        exact le_trans (le_min h1 h2) (P.min_ord_le_ord_add hne)

omit [IsAlgClosed K] in
/-- If `u : Fin n → E` has strictly distinct `P`-orders and `c : Fin n → K` is not identically
zero, then `∑ a, c a • u a ≠ 0` and its `P`-order equals the minimum of `P.ord (u a)` over
`c a ≠ 0`. -/
theorem ord_sum_eq_inf_of_place_adapted (P : Place K E) {n : ℕ} {u : Fin n → E}
    (hu_ne : ∀ a, u a ≠ 0) (hu_inj : Function.Injective (fun a ↦ P.ord (u a)))
    {c : Fin n → K} (hc : ∃ a, c a ≠ 0) :
    ∀ [DecidablePred fun a : Fin n ↦ c a ≠ 0],
    let supp := Finset.univ.filter fun a : Fin n ↦ c a ≠ 0
    have hne : supp.Nonempty := by
      obtain ⟨a, ha⟩ := hc; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    ∑ a : Fin n, c a • u a ≠ 0 ∧
    P.ord (∑ a : Fin n, c a • u a) = supp.inf' hne (fun a ↦ P.ord (u a)) := by
  classical
  intro _ supp hne
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ P.ord (u a))
  have ha₀_ne : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have hca₀_ne : algebraMap K E (c a₀) ≠ 0 := fun h0 ↦
    ha₀_ne ((algebraMap K E).injective (h0.trans (map_zero _).symm))
  have hterm₀_ne : c a₀ • u a₀ ≠ 0 := by
    rw [Algebra.smul_def]; exact mul_ne_zero hca₀_ne (hu_ne a₀)
  have hterm₀_ord : P.ord (c a₀ • u a₀) = P.ord (u a₀) := by
    rw [Algebra.smul_def, P.ord_mul hca₀_ne (hu_ne a₀), P.ord_algebraMap, zero_add]
  have hrest_gt : ∀ a ∈ Finset.univ.erase a₀, c a • u a ≠ 0 →
      P.ord (u a₀) + 1 ≤ P.ord (c a • u a) := by
    intro a ha hne_a
    have hca : c a ≠ 0 := fun h0 ↦ hne_a (by simp [h0])
    have hcalg : algebraMap K E (c a) ≠ 0 := fun h0 ↦
      hca ((algebraMap K E).injective (h0.trans (map_zero _).symm))
    have hle : P.ord (u a₀) ≤ P.ord (u a) := by
      rw [← ha₀_eq]
      exact Finset.inf'_le (fun b ↦ P.ord (u b)) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩)
    have hne_ord : P.ord (u a₀) ≠ P.ord (u a) := fun heq ↦
      Finset.ne_of_mem_erase ha (hu_inj heq.symm)
    rw [Algebra.smul_def, P.ord_mul hcalg (hu_ne a), P.ord_algebraMap, zero_add]
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  by_cases hrest0 : ∑ a ∈ Finset.univ.erase a₀, c a • u a = 0
  · rw [hrest0, add_zero, ha₀_eq]
    exact ⟨hterm₀_ne, hterm₀_ord⟩
  · have hrest_ord : P.ord (u a₀) + 1 ≤ P.ord (∑ a ∈ Finset.univ.erase a₀, c a • u a) :=
      le_ord_finset_sum P hrest_gt hrest0
    have hlt : P.ord (c a₀ • u a₀) < P.ord (∑ a ∈ Finset.univ.erase a₀, c a • u a) := by
      rw [hterm₀_ord]; omega
    have hsum_ne : c a₀ • u a₀ + ∑ a ∈ Finset.univ.erase a₀, c a • u a ≠ 0 := by
      intro h0
      have heq : c a₀ • u a₀ = -(∑ a ∈ Finset.univ.erase a₀, c a • u a) :=
        eq_neg_of_add_eq_zero_left h0
      have hord_eq : P.ord (c a₀ • u a₀) = P.ord (∑ a ∈ Finset.univ.erase a₀, c a • u a) := by
        rw [heq, Place.ord_neg]
      omega
    have hord := P.ord_add_eq_min_of_ord_ne hterm₀_ne hrest0 (ne_of_lt hlt)
    rw [min_eq_left hlt.le, hterm₀_ord] at hord
    exact ⟨hsum_ne, hord.trans ha₀_eq.symm⟩

omit [IsAlgClosed K] in
/-- Every nonzero element `v` in the `K`-span of a `P`-adapted basis `u` has `P.ord v` in the
range of `P.ord ∘ u`. -/
theorem ord_mem_range_of_place_adapted (P : Place K E) {n : ℕ} {u : Fin n → E}
    (hu_li : LinearIndependent K u) (hu_inj : Function.Injective (fun a ↦ P.ord (u a)))
    {v : E} (hv : v ≠ 0) (hv_mem : v ∈ Submodule.span K (Set.range u)) :
    ∃ a : Fin n, P.ord v = P.ord (u a) := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, rfl⟩ := hv_mem
  have hc : ∃ a, c a ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (Finset.sum_eq_zero fun a _ ↦ by simp [h0 a])
  have hspec := ord_sum_eq_inf_of_place_adapted P (fun a ↦ hu_li.ne_zero a) hu_inj hc
  let supp := Finset.univ.filter fun a : Fin n ↦ c a ≠ 0
  have hne : supp.Nonempty := by
    obtain ⟨a, ha⟩ := hc; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨a₀, _, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ P.ord (u a))
  exact ⟨a₀, hspec.2.trans ha₀_eq⟩

omit [IsAlgClosed K] in
/-- Two `P`-adapted `K`-bases of the same `K`-subspace have the exact same `Finset` of `P`-orders
and the exact same sum of `P`-orders. -/
theorem image_ord_eq_of_place_adapted (P : Place K E) {n : ℕ} {u w : Fin n → E}
    (hu_li : LinearIndependent K u) (hw_li : LinearIndependent K w)
    (hsp : Submodule.span K (Set.range w) = Submodule.span K (Set.range u))
    (hu_inj : Function.Injective (fun a ↦ P.ord (u a)))
    (hw_inj : Function.Injective (fun a ↦ P.ord (w a))) :
    Finset.univ.image (fun a : Fin n ↦ P.ord (w a)) =
      Finset.univ.image (fun a : Fin n ↦ P.ord (u a)) ∧
    ∑ a : Fin n, P.ord (w a) = ∑ a : Fin n, P.ord (u a) := by
  classical
  have hsub : Finset.univ.image (fun a : Fin n ↦ P.ord (w a)) ⊆
      Finset.univ.image (fun a : Fin n ↦ P.ord (u a)) := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    have hmem : w a ∈ Submodule.span K (Set.range u) := hsp ▸ Submodule.subset_span ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := ord_mem_range_of_place_adapted P hu_li hu_inj (hw_li.ne_zero a) hmem
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
  have hcard_w : (Finset.univ.image (fun a : Fin n ↦ P.ord (w a))).card = n := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
  have hcard_u : (Finset.univ.image (fun a : Fin n ↦ P.ord (u a))).card = n := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  have himg : Finset.univ.image (fun a : Fin n ↦ P.ord (w a)) =
      Finset.univ.image (fun a : Fin n ↦ P.ord (u a)) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨himg, ?_⟩
  have hsum_w : ∑ a : Fin n, P.ord (w a) =
      ∑ z ∈ Finset.univ.image (fun a : Fin n ↦ P.ord (w a)), z :=
    (Finset.sum_image (f := id) (g := fun a ↦ P.ord (w a)) (fun a _ b _ h ↦ hw_inj h)).symm
  have hsum_u : ∑ a : Fin n, P.ord (u a) =
      ∑ z ∈ Finset.univ.image (fun a : Fin n ↦ P.ord (u a)), z :=
    (Finset.sum_image (f := id) (g := fun a ↦ P.ord (u a)) (fun a _ b _ h ↦ hu_inj h)).symm
  rw [hsum_w, hsum_u, himg]

/-- For a `P`-adapted basis `u` of `U ⊆ E` and ANY `K`-basis `w` of `U`, we have
`∑ a, P.ord (w a) ≤ ∑ a, P.ord (u a)`, with equality if and only if `P.ord ∘ w` is injective
(and in that case the `P`-order sets coincide). -/
theorem sum_ord_le_of_place_adapted (hE : IsFunctionField K E) (P : Place K E)
    {n : ℕ} {u w : Fin n → E}
    (hu_li : LinearIndependent K u) (hw_li : LinearIndependent K w)
    (hsp : Submodule.span K (Set.range w) = Submodule.span K (Set.range u))
    (hu_inj : Function.Injective (fun a ↦ P.ord (u a))) :
    ∑ a : Fin n, P.ord (w a) ≤ ∑ a : Fin n, P.ord (u a) ∧
    (∑ a : Fin n, P.ord (w a) = ∑ a : Fin n, P.ord (u a) →
      Function.Injective (fun a ↦ P.ord (w a)) ∧
      Finset.univ.image (fun a ↦ P.ord (w a)) =
        Finset.univ.image (fun a ↦ P.ord (u a))) := by
  classical
  by_cases hn : n = 0
  · subst hn; exact ⟨by simp, fun _ ↦ ⟨fun a ↦ a.elim0, by simp⟩⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  let B : ℤ := Finset.univ.sup' hne fun a ↦ P.ord (u a)
  have hord_leB : ∀ v : E, v ≠ 0 → v ∈ Submodule.span K (Set.range u) → P.ord v ≤ B := by
    intro v hv hv_mem
    obtain ⟨a, ha⟩ := ord_mem_range_of_place_adapted P hu_li hu_inj hv hv_mem
    rw [ha]; exact Finset.le_sup' (fun b ↦ P.ord (u b)) (Finset.mem_univ a)
  have htrans : ∀ {z : Fin n → E} (_ : LinearIndependent K z)
      (_ : Submodule.span K (Set.range z) = Submodule.span K (Set.range u))
      {a b : Fin n} (_ : a ≠ b) (_ : P.ord (z a) = P.ord (z b)),
      ∃ z' : Fin n → E, LinearIndependent K z' ∧
        Submodule.span K (Set.range z') = Submodule.span K (Set.range u) ∧
        ∑ t : Fin n, P.ord (z t) < ∑ t : Fin n, P.ord (z' t) := by
    intro z hz_li hz_sp a b hne_ab hab
    have h1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
    have hmem : z a / z b ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, P.ord_div (hz_li.ne_zero a) (hz_li.ne_zero b),
        hab, sub_self]
    obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp h1) _ hmem
    let z' : Fin n → E := Function.update z a (z a - c • z b)
    have hz'_li : LinearIndependent K z' := by
      rw [Fintype.linearIndependent_iff]; intro μ hμ
      have hexp : ∑ t : Fin n, (μ t + (if t = b then -(μ a * c) else 0)) • z t = 0 := by
        rw [← hμ]
        have h1' : ∑ t : Fin n, μ t • z' t =
            μ a • (z a - c • z b) + ∑ t ∈ Finset.univ.erase a, μ t • z t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          congr 1
          · simp [z']
          · refine Finset.sum_congr rfl fun t ht ↦ by simp [z', Finset.ne_of_mem_erase ht]
        have h2' : ∑ t : Fin n, μ t • z t =
            μ a • z a + ∑ t ∈ Finset.univ.erase a, μ t • z t :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_smul, h1', h2', smul_sub, smul_smul]
        abel
      have h0 := Fintype.linearIndependent_iff.mp hz_li _ hexp
      have hμa : μ a = 0 := by
        have h1' := h0 a; simp only [hne_ab, ↓reduceIte, add_zero] at h1'; exact h1'
      intro t
      have h1' := h0 t; simp only [hμa, zero_mul, neg_zero, ite_self, add_zero] at h1'; exact h1'
    have hz'_sp : Submodule.span K (Set.range z') = Submodule.span K (Set.range u) := by
      rw [← hz_sp]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        by_cases hta : t = a
        · subst t; simp only [z', Function.update_self]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, rfl⟩)
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩))
        · simp only [z', Function.update_of_ne hta]; exact Submodule.subset_span ⟨t, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        by_cases hta : t = a
        · subst t
          have hza_eq : z a = z' a + c • z' b := by
            simp [z', Function.update_of_ne (Ne.symm hne_ab)]
          rw [hza_eq]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨a, rfl⟩)
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩))
        · have : z t = z' t := by simp [z', hta]
          rw [this]; exact Submodule.subset_span ⟨t, rfl⟩
    have hv'_ne : z a - c • z b ≠ 0 := by have := hz'_li.ne_zero a; simpa [z'] using this
    have hdiff_ne : z a / z b - algebraMap K E c ≠ 0 := fun hd ↦ hv'_ne (by
      have h2 := sub_eq_zero.mp hd
      rw [Algebra.smul_def, ← h2, div_mul_cancel₀ _ (hz_li.ne_zero b), sub_self])
    have hpos : 0 < P.ord (z a / z b - algebraMap K E c) :=
      (P.valuation_lt_one_iff_ord_pos hdiff_ne).mp hc
    have hord_lt : P.ord (z a) < P.ord (z a - c • z b) := by
      have heq : z a - c • z b = (z a / z b - algebraMap K E c) * z b := by
        rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ (hz_li.ne_zero b)]
      rw [heq, P.ord_mul hdiff_ne (hz_li.ne_zero b), ← hab]; linarith
    refine ⟨z', hz'_li, hz'_sp, ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ t ∈ Finset.univ.erase a, P.ord (z' t) =
        ∑ t ∈ Finset.univ.erase a, P.ord (z t) :=
      Finset.sum_congr rfl fun t ht ↦ by simp [z', Finset.ne_of_mem_erase ht]
    rw [hrest]; simp only [z', Function.update_self]; linarith
  suffices hrec : ∀ (k : ℕ) (z : Fin n → E),
      LinearIndependent K z → Submodule.span K (Set.range z) = Submodule.span K (Set.range u) →
      ((n : ℤ) * B - ∑ a : Fin n, P.ord (z a)).toNat ≤ k →
      ∑ a : Fin n, P.ord (z a) ≤ ∑ a : Fin n, P.ord (u a) ∧
      (∑ a : Fin n, P.ord (z a) = ∑ a : Fin n, P.ord (u a) →
        Function.Injective (fun a ↦ P.ord (z a)) ∧
        Finset.univ.image (fun a ↦ P.ord (z a)) =
          Finset.univ.image (fun a ↦ P.ord (u a))) by
    exact hrec _ w hw_li hsp le_rfl
  intro k
  induction k with
  | zero =>
    intro z hz_li hz_sp hslack
    have hz_inj : Function.Injective (fun a ↦ P.ord (z a)) := by
      intro a b hab; by_contra hne_ab
      obtain ⟨z', hz'_li, hz'_sp, hinc⟩ := htrans hz_li hz_sp hne_ab hab
      have hle_z' : ∑ t : Fin n, P.ord (z' t) ≤ (n : ℤ) * B := by
        calc ∑ t : Fin n, P.ord (z' t) ≤ ∑ _t : Fin n, B := Finset.sum_le_sum fun t _ ↦
              hord_leB (z' t) (hz'_li.ne_zero t) (hz'_sp ▸ Submodule.subset_span ⟨t, rfl⟩)
          _ = (n : ℤ) * B := by simp
      have hle_z : ∑ t : Fin n, P.ord (z t) ≤ (n : ℤ) * B := by
        calc ∑ t : Fin n, P.ord (z t) ≤ ∑ _t : Fin n, B := Finset.sum_le_sum fun t _ ↦
              hord_leB (z t) (hz_li.ne_zero t) (hz_sp ▸ Submodule.subset_span ⟨t, rfl⟩)
          _ = (n : ℤ) * B := by simp
      omega
    have heq := image_ord_eq_of_place_adapted P hu_li hz_li hz_sp hu_inj hz_inj
    exact ⟨heq.2.le, fun _ ↦ ⟨hz_inj, heq.1⟩⟩
  | succ k ih =>
    intro z hz_li hz_sp hslack
    by_cases hz_inj : Function.Injective (fun a ↦ P.ord (z a))
    · have heq := image_ord_eq_of_place_adapted P hu_li hz_li hz_sp hu_inj hz_inj
      exact ⟨heq.2.le, fun _ ↦ ⟨hz_inj, heq.1⟩⟩
    · simp only [Function.Injective, not_forall] at hz_inj
      obtain ⟨a, b, hab, hne_ab⟩ := hz_inj
      obtain ⟨z', hz'_li, hz'_sp, hinc⟩ := htrans hz_li hz_sp hne_ab hab
      have hle_z' : ∑ t : Fin n, P.ord (z' t) ≤ (n : ℤ) * B := by
        calc ∑ t : Fin n, P.ord (z' t) ≤ ∑ _t : Fin n, B := Finset.sum_le_sum fun t _ ↦
              hord_leB (z' t) (hz'_li.ne_zero t) (hz'_sp ▸ Submodule.subset_span ⟨t, rfl⟩)
          _ = (n : ℤ) * B := by simp
      have hstep := (ih z' hz'_li hz'_sp (by omega)).1
      exact ⟨(lt_of_lt_of_le hinc hstep).le, fun heq ↦ by omega⟩

end OrderSpectrum

section IntegrallyClosed

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
variable [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- Over an algebraically closed field `K`, any `f ∈ LaurentSeries E` that is integral over
`LaurentSeries K` (via `laurentMap (algebraMap K E)`) lies in the image of `LaurentSeries K`. -/
private theorem laurent_mem_range_of_isIntegral {f : LaurentSeries E}
    (P : Polynomial (LaurentSeries K)) (hP : P ≠ 0)
    (hroot : Polynomial.eval f (P.map (laurentMap (algebraMap K E))) = 0) :
    ∃ c : LaurentSeries K, laurentMap (algebraMap K E) c = f := by
  classical
  have hcoeff_mem : ∀ t : ℤ, f.coeff t ∈ Set.range (algebraMap K E) := by
    by_contra hnot
    push Not at hnot
    let Sbad : Set ℤ := {t : ℤ | f.coeff t ∉ Set.range (algebraMap K E)}
    have hSbad_ne : Sbad.Nonempty := hnot
    have hSbad_sub : Sbad ⊆ f.support := fun t ht ↦ by
      rw [HahnSeries.mem_support]; intro h0; exact ht ⟨0, by rw [map_zero, h0]⟩
    have hSbad_wf : Sbad.IsWF := f.isPWO_support.isWF.mono hSbad_sub
    let t₀ : ℤ := hSbad_wf.min hSbad_ne
    have ht₀_mem : t₀ ∈ Sbad := hSbad_wf.min_mem hSbad_ne
    have ht₀_min : ∀ t ∈ Sbad, t₀ ≤ t := fun t ht ↦ hSbad_wf.min_le hSbad_ne ht
    -- Split `f = f_< + g` where `f_<` is the truncation below `t₀`, which has coefficients in `K`!
    let cPre : LaurentSeries K :=
      { coeff := fun t ↦
          if h : t < t₀ ∧ f.coeff t ∈ Set.range (algebraMap K E) then Classical.choose h.2 else 0
        isPWO_support' := by
          refine f.isPWO_support.mono fun t ht ↦ ?_
          change (if h : t < t₀ ∧ f.coeff t ∈ Set.range (algebraMap K E)
            then Classical.choose h.2 else 0) ≠ 0 at ht
          split_ifs at ht with h
          · rw [HahnSeries.mem_support]; intro h1
            have h2 := Classical.choose_spec h.2
            exact ht ((algebraMap K E).injective ((h2.trans h1).trans (map_zero _).symm))
          · exact absurd rfl ht }
    let g : LaurentSeries E := f - laurentMap (algebraMap K E) cPre
    have hg_coeff_lt : ∀ t < t₀, g.coeff t = 0 := by
      intro t ht
      have hmem : f.coeff t ∈ Set.range (algebraMap K E) := by
        by_contra hbad
        exact absurd (ht₀_min t hbad) (not_le_of_gt ht)
      change f.coeff t - algebraMap K E (cPre.coeff t) = 0
      dsimp only [cPre]
      simp only [ht, hmem, and_self, ↓reduceDIte, Classical.choose_spec hmem, sub_self]
    have hg_coeff_t0 : g.coeff t₀ = f.coeff t₀ := by
      change f.coeff t₀ - algebraMap K E (cPre.coeff t₀) = f.coeff t₀
      dsimp only [cPre]
      have hnot_lt : ¬ (t₀ < t₀ ∧ f.coeff t₀ ∈ Set.range (algebraMap K E)) :=
        fun h ↦ lt_irrefl _ h.1
      simp only [hnot_lt, ↓reduceDIte, map_zero, sub_zero]
    have hg_c0_ne : g.coeff t₀ ≠ 0 := by
      rw [hg_coeff_t0]; intro h0; exact ht₀_mem ⟨0, by rw [map_zero, h0]⟩
    have hg_ne : g ≠ 0 := fun h0 ↦ hg_c0_ne (by rw [h0, HahnSeries.coeff_zero])
    have hg_ord : g.order = t₀ := by
      refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hg_c0_ne) ?_
      by_contra hlt; push Not at hlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr hg_ne (hg_coeff_lt _ hlt)
    have hg_lead : g.leadingCoeff = f.coeff t₀ := by
      rw [HahnSeries.leadingCoeff_eq, hg_ord, hg_coeff_t0]
    -- Translate `P` to `Q(X) = P(X + cPre) ≠ 0`, so `Q(g) = 0`!
    let Q : Polynomial (LaurentSeries K) := P.comp (Polynomial.X + Polynomial.C cPre)
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have h1 : Q.comp (Polynomial.X - Polynomial.C cPre) = 0 := by rw [h0, Polynomial.zero_comp]
      rw [Polynomial.comp_assoc] at h1
      have hid : (Polynomial.X + Polynomial.C cPre).comp (Polynomial.X - Polynomial.C cPre) =
          Polynomial.X := by simp [Polynomial.add_comp, Polynomial.C_comp]
      rw [hid, Polynomial.comp_X] at h1
      exact hP h1
    have hQ_root : Polynomial.eval g (Q.map (laurentMap (algebraMap K E))) = 0 := by
      rw [show Q.map (laurentMap (algebraMap K E)) =
          (P.map (laurentMap (algebraMap K E))).comp
            (Polynomial.X + Polynomial.C (laurentMap (algebraMap K E) cPre)) by
        simp [Q, Polynomial.map_comp], Polynomial.eval_comp]
      simp [g, hroot]
    -- Take minimal valuation `M = min_{j ∈ Q.support} ((Q.coeff j).order + j * t₀)`!
    have hQsupp_ne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
    let M : ℤ := Q.support.inf' hQsupp_ne fun j ↦ (Q.coeff j).order + (j : ℤ) * t₀
    have hM_le : ∀ j ∈ Q.support, M ≤ (Q.coeff j).order + (j : ℤ) * t₀ := fun j hj ↦
      Finset.inf'_le _ hj
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
      Finset.exists_mem_eq_inf' hQsupp_ne (fun j ↦ (Q.coeff j).order + (j : ℤ) * t₀)
    let R : Polynomial K := ∑ j ∈ Q.support,
      if (Q.coeff j).order + (j : ℤ) * t₀ = M then
        Polynomial.monomial j (Q.coeff j).leadingCoeff
      else 0
    have hR_ne : R ≠ 0 := by
      intro h0
      have h1 := congrArg (fun p : Polynomial K ↦ p.coeff j₀) h0
      have h1' : ∑ j ∈ Q.support,
          (if (Q.coeff j).order + (j : ℤ) * t₀ = M then
            Polynomial.monomial j (Q.coeff j).leadingCoeff else 0).coeff j₀ = 0 := by
        have hsumc : R.coeff j₀ = ∑ j ∈ Q.support,
            (if (Q.coeff j).order + (j : ℤ) * t₀ = M then
              Polynomial.monomial j (Q.coeff j).leadingCoeff else 0).coeff j₀ := by
          dsimp only [R]
          exact map_sum (Polynomial.lcoeff K j₀) _ Q.support
        rw [← hsumc, h0, Polynomial.coeff_zero]
      have h2 : ∑ j ∈ Q.support,
          (if (Q.coeff j).order + (j : ℤ) * t₀ = M then
            Polynomial.monomial j (Q.coeff j).leadingCoeff else 0).coeff j₀ =
          (Q.coeff j₀).leadingCoeff := by
        rw [← Finset.add_sum_erase _ _ hj₀_mem]
        have hself : (if (Q.coeff j₀).order + (j₀ : ℤ) * t₀ = M then
            Polynomial.monomial j₀ (Q.coeff j₀).leadingCoeff else 0).coeff j₀ =
            (Q.coeff j₀).leadingCoeff := by
          have hMeq0 : (Q.coeff j₀).order + (j₀ : ℤ) * t₀ = M := hj₀_eq.symm
          simp [hMeq0]
        have hrest : ∑ j ∈ Q.support.erase j₀,
            (if (Q.coeff j).order + (j : ℤ) * t₀ = M then
              Polynomial.monomial j (Q.coeff j).leadingCoeff else 0).coeff j₀ = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          split_ifs
          · rw [Polynomial.coeff_monomial_of_ne _ (Finset.ne_of_mem_erase hj).symm]
          · simp
        rw [hself, hrest, add_zero]
      rw [h2] at h1'
      exact HahnSeries.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj₀_mem) h1'
    -- Show `Polynomial.aeval (g.leadingCoeff) R = 0` by taking the `T^M`-coefficient of `Q(g) = 0`!
    have hR_root : Polynomial.aeval g.leadingCoeff R = 0 := by
      have hzero : (Polynomial.eval g (Q.map (laurentMap (algebraMap K E)))).coeff M = 0 := by
        rw [hQ_root, HahnSeries.coeff_zero]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, HahnSeries.coeff_sum]
        at hzero
      rw [← hzero, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hqj_ne : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
      have hgj_ne : g ^ j ≠ 0 := pow_ne_zero j hg_ne
      have hprod_ord :
          (laurentMap (algebraMap K E) (Q.coeff j) * g ^ j).order =
            (Q.coeff j).order + (j : ℤ) * t₀ := by
        have hmap_ne : laurentMap (algebraMap K E) (Q.coeff j) ≠ 0 := fun h0 ↦
          hqj_ne ((laurentMap_injective (algebraMap K E).injective) (h0.trans (map_zero _).symm))
        have hord_pow : ∀ m : ℕ, (g ^ m).order = (m : ℤ) * g.order := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m hg_ne) hg_ne, ihm]; push_cast; ring
        rw [HahnSeries.order_mul hmap_ne hgj_ne, laurentMap_order (algebraMap K E).injective,
          hord_pow j, hg_ord]
      by_cases hMeq : (Q.coeff j).order + (j : ℤ) * t₀ = M
      · simp only [hMeq, ↓reduceIte, Polynomial.aeval_monomial]
        rw [← hMeq, ← hprod_ord, ← HahnSeries.leadingCoeff_eq]
        have hlc_map : (laurentMap (algebraMap K E) (Q.coeff j)).leadingCoeff =
            algebraMap K E (Q.coeff j).leadingCoeff := by
          rw [HahnSeries.leadingCoeff_eq, laurentMap_order (algebraMap K E).injective,
            HahnSeries.leadingCoeff_eq]; rfl
        have hlc_pow : ∀ m : ℕ, (g ^ m).leadingCoeff = g.leadingCoeff ^ m := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ihm]
        rw [HahnSeries.leadingCoeff_mul, hlc_pow, hlc_map]
      · simp only [hMeq, ↓reduceIte, map_zero]
        have hlt : M < (laurentMap (algebraMap K E) (Q.coeff j) * g ^ j).order := by
          rw [hprod_ord]; exact lt_of_le_of_ne (hM_le j hj) (Ne.symm hMeq)
        exact (HahnSeries.coeff_eq_zero_of_lt_order hlt).symm
    have halg : IsAlgebraic K g.leadingCoeff := ⟨R, hR_ne, hR_root⟩
    have hmemK : g.leadingCoeff ∈ Set.range (algebraMap K E) :=
      (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
        TauCeti.isIntegrallyClosedIn_of_isAlgClosed) g.leadingCoeff halg
    rw [hg_lead] at hmemK
    exact ht₀_mem hmemK
  refine ⟨⟨fun t ↦ Classical.choose (hcoeff_mem t), ?_⟩, ?_⟩
  · refine f.isPWO_support.mono fun t ht ↦ ?_
    rw [HahnSeries.mem_support]; intro h0
    have h1 := Classical.choose_spec (hcoeff_mem t)
    exact ht ((algebraMap K E).injective ((h1.trans h0).trans (map_zero _).symm))
  · ext t; exact Classical.choose_spec (hcoeff_mem t)

/-- For any `EllipticChainSpec` of genus `g ≥ 1`, the base field `LaurentSeries K` is integrally
closed in `F`. -/
theorem isIntegrallyClosedIn (S : EllipticChainSpec hE p q e g hF) (hg : 1 ≤ g) :
    IsIntegrallyClosedIn (LaurentSeries K) F := by
  rw [isIntegrallyClosedIn_iff_forall_isAlgebraic]
  intro x hx
  have hx_int : _root_.IsIntegral (LaurentSeries K) x := hx.isIntegral
  obtain ⟨P, hPmonic, hProot⟩ := hx_int
  let i0 : Fin g := ⟨0, hg⟩
  have hPne : P ≠ 0 := hPmonic.ne_zero
  have heval_root :
      Polynomial.eval (S.eval i0 x) (P.map (laurentMap (algebraMap K E))) = 0 := by
    have h1 := congrArg (S.eval i0) hProot
    rw [map_zero, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at h1
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, S.eval_scalar, map_pow]
  obtain ⟨c, hc⟩ := laurent_mem_range_of_isIntegral P hPne heval_root
  refine ⟨c, (S.eval i0).injective ?_⟩
  rw [S.eval_scalar, hc]

end IntegrallyClosed

section ParticleFreezing

/-- Elementary integer sum lower bound: any `n` distinct nonnegative integers have sum at least
`n * (n - 1) / 2` (stated multiplied by 2 to avoid integer division), with equality iff the set is
`{0, 1, ..., n - 1}`. -/
private theorem two_mul_sum_ge_of_nonneg_inj {n : ℕ} {f : Fin n → ℤ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_inj : Function.Injective f) :
    (n : ℤ) * ((n : ℤ) - 1) ≤ 2 * ∑ a : Fin n, f a ∧
    (2 * ∑ a : Fin n, f a = (n : ℤ) * ((n : ℤ) - 1) →
      Finset.univ.image f = (Finset.range n).image (fun k : ℕ ↦ (k : ℤ))) := by
  classical
  let T : Finset ℤ := Finset.univ.image f
  have hT_card : T.card = n := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let emb : Fin n ↪o ℤ := T.orderEmbOfFin hT_card
  have hemb_mem : ∀ r : Fin n, emb r ∈ T := fun r ↦ Finset.orderEmbOfFin_mem T hT_card r
  have hemb_ge : ∀ r : Fin n, (r : ℤ) ≤ emb r := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hemb_mem ⟨0, hr⟩)
      rw [← ha]; exact hf_nn a
    | succ r ihr =>
      have h1 : (r : ℤ) ≤ emb ⟨r, Nat.lt_of_succ_lt hr⟩ := ihr (Nat.lt_of_succ_lt hr)
      have h2 : emb ⟨r, Nat.lt_of_succ_lt hr⟩ < emb ⟨r + 1, hr⟩ :=
        emb.strictMono (Nat.lt_succ_self r)
      push_cast; omega
  have hsum_eq : ∑ a : Fin n, f a = ∑ r : Fin n, emb r := by
    have h1 : ∑ a : Fin n, f a = ∑ z ∈ T, z :=
      (Finset.sum_image (f := id) (g := f) (fun a _ b _ h ↦ hf_inj h)).symm
    have hrange : Finset.univ.image emb = T := Finset.coe_injective (by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin T hT_card])
    have h2 : ∑ r : Fin n, emb r = ∑ z ∈ T, z := by
      rw [← hrange]
      exact (Finset.sum_image (f := id) (g := emb) (fun a _ b _ h ↦ emb.injective h)).symm
    rw [h1, h2]
  have hsum_fin : 2 * ∑ r : Fin n, (r : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    suffices ∀ m : ℕ, 2 * ∑ r : Fin m, (r : ℤ) = (m : ℤ) * ((m : ℤ) - 1) from this n
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [Fin.sum_univ_castSucc]; push_cast
      have : ∑ r : Fin m, ((r.castSucc : Fin (m + 1)) : ℤ) = ∑ r : Fin m, (r : ℤ) := rfl
      linarith [ihm]
  have hle : ∑ r : Fin n, (r : ℤ) ≤ ∑ r : Fin n, emb r :=
    Finset.sum_le_sum fun r _ ↦ hemb_ge r
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have heq_r : ∀ r : Fin n, emb r = (r : ℤ) := by
    intro r
    by_contra hne
    have hlt : (r : ℤ) < emb r := lt_of_le_of_ne (hemb_ge r) (Ne.symm hne)
    have hstrict : ∑ t : Fin n, (t : ℤ) < ∑ t : Fin n, emb t :=
      Finset.sum_lt_sum (fun t _ ↦ hemb_ge t) ⟨r, Finset.mem_univ r, hlt⟩
    linarith
  have hrange : Finset.univ.image emb = T := Finset.coe_injective (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin T hT_card])
  change T = _; rw [← hrange]
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r.1, r.2, (heq_r r).symm⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, heq_r ⟨k, hk⟩⟩

/-- **Particle-freezing rigidity on an elliptic chain**: if `S : Fin g → Finset ℤ` (`g ≥ 1`)
starts at `{0, 1, ..., g - 1}`, advances from `k` to `k + 1` by keeping `x k ∈ S k` fixed and
incrementing all other `g - 1` elements by `+1` while preserving cardinality `g`, and ends with
`S (g - 1)` having every element obtained as `2g - 3 - β` (for `β ≠ β*`) or `2g - 2 - β*` (for
`β*`) over `β ∈ {0, ..., g - 1}`, then **`x k = 2 * k` for every `k : Fin g`**! -/
theorem particle_freezing {g : ℕ} (hg : 1 ≤ g) (S : Fin g → Finset ℤ) (x : Fin g → ℤ)
    (hcard : ∀ k : Fin g, (S k).card = g)
    (hS0 : S ⟨0, hg⟩ = (Finset.range g).image (fun m : ℕ ↦ (m : ℤ)))
    (hx_mem : ∀ k : Fin g, x k ∈ S k)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < g),
      S ⟨k + 1, hk⟩ = insert (x ⟨k, Nat.lt_of_succ_lt hk⟩)
        (((S ⟨k, Nat.lt_of_succ_lt hk⟩).erase (x ⟨k, Nat.lt_of_succ_lt hk⟩)).image (· + 1)))
    (hSend : ∃ j0 : Fin g,
      x ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ = 2 * (g : ℤ) - 2 - (j0 : ℤ) ∧
      S ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ =
        insert (2 * (g : ℤ) - 2 - (j0 : ℤ))
          ((Finset.univ.erase j0).image (fun j : Fin g ↦ 2 * (g : ℤ) - 3 - (j : ℤ)))) :
    ∀ k : Fin g, x k = 2 * (k : ℤ) := by
  classical
  -- Step 1: Identify `j0 = 0` at the right endpoint `g - 1`!
  obtain ⟨j0, hxj0, hSg_eq⟩ := hSend
  have hj0_zero : j0.1 = 0 := by
    by_contra hj0_ne
    let j1 : Fin g := ⟨j0.1 - 1, by omega⟩
    have hj1_ne : j1 ≠ j0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [j1] at this; omega
    have hdup : (2 * (g : ℤ) - 2 - (j0 : ℤ)) ∈
        (Finset.univ.erase j0).image (fun j : Fin g ↦ 2 * (g : ℤ) - 3 - (j : ℤ)) := by
      refine Finset.mem_image.mpr ⟨j1, Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j1⟩, ?_⟩
      dsimp only [j1]; omega
    have hcard_lt : (S ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩).card ≤ g - 1 := by
      rw [hSg_eq, Finset.insert_eq_of_mem hdup]
      calc ((Finset.univ.erase j0).image _).card ≤ (Finset.univ.erase j0).card :=
            Finset.card_image_le
        _ = g - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]
    have := hcard ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
    omega
  -- Step 2: Sorted enumeration `p k := (S k).orderEmbOfFin (hcard k) : Fin g ↪o ℤ`!
  let p : Fin g → (Fin g ↪o ℤ) := fun k ↦ (S k).orderEmbOfFin (hcard k)
  have hp_range : ∀ k : Fin g, Finset.univ.image (p k) = S k := fun k ↦ Finset.coe_injective (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin])
  -- `p 0 r = r`
  have hp0 : ∀ r : Fin g, p ⟨0, hg⟩ r = (r : ℤ) := by
    have hstrict : StrictMono (fun r : Fin g ↦ (r : ℤ)) := fun a b h ↦
      Int.ofNat_lt.mpr h
    have hmem0 : ∀ r : Fin g, (r : ℤ) ∈ S ⟨0, hg⟩ := fun r ↦ by
      rw [hS0]; exact Finset.mem_image.mpr ⟨r.1, Finset.mem_range.mpr r.2, rfl⟩
    intro r; exact (congrFun (Finset.orderEmbOfFin_unique (hcard ⟨0, hg⟩) hmem0 hstrict) r).symm
  -- `p (g - 1) r = if r = g - 1 then 2g - 2 else g - 2 + r`
  have hpg : ∀ r : Fin g, p ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ r =
      if r.1 = g - 1 then 2 * (g : ℤ) - 2 else (g : ℤ) - 2 + (r : ℤ) := by
    let fgFun : Fin g → ℤ := fun r ↦
      if r.1 = g - 1 then 2 * (g : ℤ) - 2 else (g : ℤ) - 2 + (r : ℤ)
    have hstrict : StrictMono fgFun := by
      intro a b hab
      dsimp only [fgFun]
      split_ifs with ha hb hb
      · exfalso; have : a.1 < b.1 := hab; omega
      · exfalso; have : a.1 < b.1 := hab; have := b.2; omega
      · have := a.2; omega
      · have : a.1 < b.1 := hab; omega
    have hmemg : ∀ r : Fin g, fgFun r ∈ S ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ := by
      intro r; rw [hSg_eq]; dsimp only [fgFun]
      by_cases hr : r.1 = g - 1
      · simp only [hr, ↓reduceIte]
        have h0 : (j0 : ℤ) = 0 := by exact_mod_cast hj0_zero
        simp only [h0, sub_zero]; exact Finset.mem_insert_self _ _
      · simp only [hr, ↓reduceIte]
        apply Finset.mem_insert_of_mem
        let j : Fin g := ⟨g - 1 - r.1, by omega⟩
        have hj_ne : j ≠ j0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [j] at this; omega
        refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩, ?_⟩
        dsimp only [j]; have := r.2; omega
    intro r
    exact (congrFun (Finset.orderEmbOfFin_unique (hcard ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩)
      hmemg hstrict) r).symm
  -- Step 3: For each `k : Fin g`, let `idx k : Fin g` be the unique rank with `p k (idx k) = x k`!
  have hex_idx : ∀ k : Fin g, ∃ r : Fin g, p k r = x k := fun k ↦ by
    have hmem : x k ∈ Finset.univ.image (p k) := (hp_range k).symm ▸ hx_mem k
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    exact ⟨r, hr⟩
  let idx : Fin g → Fin g := fun k ↦ Classical.choose (hex_idx k)
  have hidx_eq : ∀ k : Fin g, p k (idx k) = x k := fun k ↦ Classical.choose_spec (hex_idx k)
  -- Step 4: At step `k → k + 1`, `p (k + 1) r = p k r + (if r = idx k then 0 else 1)`!
  have hp_step : ∀ (k : ℕ) (hk : k + 1 < g) (r : Fin g),
      p ⟨k + 1, hk⟩ r = p ⟨k, Nat.lt_of_succ_lt hk⟩ r +
        if r = idx ⟨k, Nat.lt_of_succ_lt hk⟩ then 0 else 1 := by
    intro k hk
    let k0 : Fin g := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin g := ⟨k + 1, hk⟩
    let stepFun : Fin g → ℤ := fun r ↦ p k0 r + if r = idx k0 then 0 else 1
    have hstep_mem : ∀ r : Fin g, stepFun r ∈ S k1 := by
      intro r
      rw [hstep k hk]; dsimp only [stepFun]
      by_cases hr : r = idx k0
      · subst hr; simp only [↓reduceIte, add_zero, hidx_eq k0]; exact Finset.mem_insert_self _ _
      · simp only [hr, ↓reduceIte]
        apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨p k0 r, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
        · intro heq; exact hr ((p k0).injective (heq.trans (hidx_eq k0).symm))
        · rw [← hp_range k0]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    have hstep_inj : Function.Injective stepFun := by
      have hsurj : S k1 ⊆ Finset.univ.image stepFun := by
        intro z hz
        rw [hstep k hk] at hz
        rcases Finset.mem_insert.mp hz with rfl | hmem_img
        · exact Finset.mem_image.mpr ⟨idx k0, Finset.mem_univ _,
            by simp only [stepFun, ↓reduceIte, add_zero, hidx_eq k0]; rfl⟩
        · obtain ⟨y, hy_er, rfl⟩ := Finset.mem_image.mp hmem_img
          obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hy_er
          rw [← hp_range k0] at hy_mem
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy_mem
          have hr_ne : r ≠ idx k0 := fun h ↦ hy_ne (h ▸ hidx_eq k0)
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [stepFun, hr_ne]⟩
      have hcard_ge : g ≤ (Finset.univ.image stepFun).card := by
        have hle1 := Finset.card_le_card hsurj
        rw [hcard k1] at hle1; exact hle1
      have hcard_eq : (Finset.univ.image stepFun).card = (Finset.univ : Finset (Fin g)).card := by
        have hle := Finset.card_image_le (f := stepFun) (s := Finset.univ)
        rw [Finset.card_fin] at hle ⊢; omega
      intro a b hab
      exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hstep_mono : StrictMono stepFun := by
      intro a b hab
      have hlt_p : p k0 a < p k0 b := (p k0).strictMono hab
      have hne_s : stepFun a ≠ stepFun b := fun h ↦ (ne_of_lt hab) (hstep_inj h)
      dsimp only [stepFun] at hne_s ⊢
      split_ifs at hne_s ⊢ <;> omega
    intro r; exact (congrFun (Finset.orderEmbOfFin_unique (hcard k1) hstep_mem hstep_mono) r).symm
  -- Step 5: Telescoping formula for `p k r`!
  have hp_tele : ∀ (k : ℕ) (hk : k < g) (r : Fin g),
      p ⟨k, hk⟩ r = (r : ℤ) + (k : ℤ) -
        (((Finset.range k).filter fun j ↦
          ∃ hj : j < g, idx ⟨j, hj⟩ = r).card : ℤ) := by
    intro k
    induction k with
    | zero => intro hk r; simp [hp0 r]
    | succ k ihk =>
      intro hk r
      have hk0 : k < g := Nat.lt_of_succ_lt hk
      rw [hp_step k hk r, ihk hk0 r]
      have hfilt : (Finset.range (k + 1)).filter (fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = r) =
          if r = idx ⟨k, hk0⟩ then
            insert k ((Finset.range k).filter fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = r)
          else
            (Finset.range k).filter fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = r := by
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hr : r = idx ⟨k, hk0⟩
        · simp [hr, hk0]
        · have hnot : ¬ (∃ hj : k < g, idx ⟨k, hj⟩ = r) := fun ⟨_, h⟩ ↦ hr h.symm
          simp [hr, hnot]
      rw [hfilt]
      by_cases hr : r = idx ⟨k, hk0⟩
      · simp only [hr, ↓reduceIte, add_zero]
        subst hr
        have hnotmem : k ∉ (Finset.range k).filter
            (fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = idx ⟨k, hk0⟩) := by
          simp
        rw [Finset.card_insert_of_notMem hnotmem]; push_cast; omega
      · simp only [hr, ↓reduceIte]; push_cast; omega
  -- Step 6: Evaluate at `k = g - 1` to get exact freeze counts!
  have hfreeze_count : ∀ r : Fin g,
      ((Finset.range (g - 1)).filter fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = r).card =
        if r.1 = g - 1 then 0 else 1 := by
    intro r
    have h1 := hp_tele (g - 1) (Nat.sub_lt hg Nat.one_pos) r
    rw [hpg r] at h1
    split_ifs at h1 ⊢ <;> omega
  -- Step 7: Each `r` with `r.1 < g - 1` freezes at a unique time `t r < g - 1`, with `t` strictly
  -- increasing!
  have hex_time : ∀ (r : ℕ) (hr : r < g - 1),
      ∃ t, ∃ ht : t < g - 1, idx ⟨t, Nat.lt_of_lt_of_le ht (Nat.sub_le g 1)⟩ =
        ⟨r, Nat.lt_of_lt_of_le hr (Nat.sub_le g 1)⟩ := by
    intro r hr
    have hcard1 := hfreeze_count ⟨r, Nat.lt_of_lt_of_le hr (Nat.sub_le g 1)⟩
    have hne : r ≠ g - 1 := by omega
    simp only [hne, ↓reduceIte] at hcard1
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [hcard1]; exact Nat.one_pos)
    obtain ⟨ht_rng, _, ht_eq⟩ := Finset.mem_filter.mp ht
    have ht_lt : t < g - 1 := Finset.mem_range.mp ht_rng
    exact ⟨t, ht_lt, ht_eq⟩
  let ftime : Fin (g - 1) → ℕ := fun r ↦ Classical.choose (hex_time r.1 r.2)
  have hftime_lt : ∀ r : Fin (g - 1), ftime r < g - 1 := fun r ↦
    (Classical.choose_spec (hex_time r.1 r.2)).choose
  have hftime_idx : ∀ r : Fin (g - 1),
      idx ⟨ftime r, by have := hftime_lt r; omega⟩ = ⟨r.1, by have := r.2; omega⟩ := fun r ↦
    (Classical.choose_spec (hex_time r.1 r.2)).choose_spec
  have hftime_uniq : ∀ (r : Fin (g - 1)) (t : ℕ) (ht : t < g - 1),
      idx ⟨t, by omega⟩ = ⟨r.1, by omega⟩ → t = ftime r := by
    intro r t ht hidx
    have hcard1 := hfreeze_count ⟨r.1, by omega⟩
    have hne : r.1 ≠ g - 1 := by omega
    simp only [hne, ↓reduceIte] at hcard1
    have hmem1 : t ∈ (Finset.range (g - 1)).filter
        (fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = ⟨r.1, by omega⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by omega, hidx⟩
    have hft_lt : ftime r < g - 1 := hftime_lt r
    have hmem2 : ftime r ∈ (Finset.range (g - 1)).filter
        (fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = ⟨r.1, by omega⟩) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hft_lt, by omega, hftime_idx r⟩
    exact Finset.card_le_one.mp hcard1.le t hmem1 (ftime r) hmem2
  -- Key monotonicity: `r.1 + 1 < g - 1 → ftime r < ftime (r + 1)`!
  have hftime_mono : ∀ (r : ℕ) (hr : r + 1 < g - 1),
      ftime ⟨r, by omega⟩ < ftime ⟨r + 1, hr⟩ := by
    intro r hr
    set t1 := ftime ⟨r + 1, hr⟩
    have ht1_lt : t1 < g - 1 := hftime_lt ⟨r + 1, hr⟩
    have ht1_succ : t1 + 1 < g := by omega
    have ht1_idx : idx ⟨t1, by omega⟩ = ⟨r + 1, by omega⟩ := hftime_idx ⟨r + 1, hr⟩
    -- At step `t1 → t1 + 1`, `r + 1` freezes while `r` advances, so `p t1 r + 1 < p t1 (r + 1)`!
    have hgap : p ⟨t1, by omega⟩ ⟨r, by omega⟩ + 1 < p ⟨t1, by omega⟩ ⟨r + 1, by omega⟩ := by
      have h1 := hp_step t1 ht1_succ ⟨r, by omega⟩
      have h2 := hp_step t1 ht1_succ ⟨r + 1, by omega⟩
      have hne_r : (⟨r, by omega⟩ : Fin g) ≠ idx ⟨t1, by omega⟩ := by
        rw [ht1_idx]; intro h; have h2 := congrArg Fin.val h; dsimp only at h2; omega
      simp only [hne_r, ↓reduceIte] at h1
      simp only [ht1_idx, ↓reduceIte, add_zero] at h2
      have hmono := (p ⟨t1 + 1, ht1_succ⟩).strictMono
        (show (⟨r, by omega⟩ : Fin g) < ⟨r + 1, by omega⟩ from Nat.lt_succ_self r)
      omega
    rw [hp_tele t1 (by omega) ⟨r, by omega⟩, hp_tele t1 (by omega) ⟨r + 1, by omega⟩] at hgap
    dsimp only at hgap
    have hpos : 0 < ((Finset.range t1).filter
        fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = ⟨r, by omega⟩).card := by omega
    obtain ⟨t0, ht0_mem⟩ := Finset.card_pos.mp hpos
    obtain ⟨ht0_rng, _, ht0_eq⟩ := Finset.mem_filter.mp ht0_mem
    have ht0_lt : t0 < t1 := Finset.mem_range.mp ht0_rng
    have ht0_eq_f : t0 = ftime ⟨r, by omega⟩ :=
      hftime_uniq ⟨r, by omega⟩ t0 (by omega) ht0_eq
    omega
  -- A strictly increasing map `ftime : Fin (g - 1) → Fin (g - 1)` is the identity!
  have hftime_id : ∀ (r : ℕ) (hr : r < g - 1), ftime ⟨r, hr⟩ = r := by
    have hge : ∀ (r : ℕ) (hr : r < g - 1), r ≤ ftime ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro _; omega
      | succ r ihr =>
        intro hr
        have h1 := ihr (by omega)
        have h2 := hftime_mono r hr
        omega
    have hle : ∀ (d : ℕ) (r : ℕ) (hr : r < g - 1), g - 1 - r = d → ftime ⟨r, hr⟩ ≤ r := by
      intro d
      induction d with
      | zero => intro r hr hd; omega
      | succ d ihd =>
        intro r hr hd
        by_cases hlast : r + 1 < g - 1
        · have h1 := ihd (r + 1) hlast (by omega)
          have h2 := hftime_mono r hlast
          omega
        · have := hftime_lt ⟨r, hr⟩; omega
    intro r hr
    exact le_antisymm (hle (g - 1 - r) r hr rfl) (hge r hr)
  -- Conclude `x k = 2 * k` for every `k : Fin g`!
  intro ⟨k, hk⟩
  by_cases hlast : k = g - 1
  · subst hlast
    rw [hxj0]; dsimp only; omega
  · have hk' : k < g - 1 := by omega
    have hidx_k : idx ⟨k, hk⟩ = ⟨k, hk⟩ := by
      have h1 := hftime_idx ⟨k, hk'⟩
      have h2 := hftime_id k hk'
      simpa [h2] using h1
    rw [← hidx_eq ⟨k, hk⟩, hidx_k, hp_tele k hk ⟨k, hk⟩]
    have hemp : ((Finset.range k).filter
        fun j ↦ ∃ hj : j < g, idx ⟨j, hj⟩ = ⟨k, hk⟩).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj ⟨_, hj_eq⟩
      have hjk : j < k := Finset.mem_range.mp hj
      have h1 := hftime_uniq ⟨k, hk'⟩ j (by omega) hj_eq
      rw [hftime_id k hk'] at h1; omega
    rw [hemp]; dsimp only; omega

end ParticleFreezing

section CanonicalAspectRigidity

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
variable [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- On an elliptic curve `E` with `p - q` non-torsion, among any family `u : Fin n → E` of
nonzero functions in `L(D_E)` with strictly distinct `p`-orders, AT MOST ONE index `a` can satisfy
`vanishP D i (u a) + vanishQ D i (u a) = Divisor.degree D`. -/
theorem at_most_one_tight (S : EllipticChainSpec hE p q e g hF)
    (hpq : p ≠ q)
    (hnontors : ∀ m : ℤ, m ≠ 0 →
      ¬ (Place.orderSystem hE).LinearlyEquivalent
          (m • WeilDivisor.ofPoint p) (m • WeilDivisor.ofPoint q))
    (D : Divisor (LaurentSeries K) F) (i : Fin g) {n : ℕ} {u : Fin n → E}
    (hu_ne : ∀ a, u a ≠ 0) (hu_mem : ∀ a, u a ∈ riemannRochSpace (S.aspectDivisor D i))
    (hu_pinj : Function.Injective (fun a ↦ p.ord (u a)))
    {a b : Fin n}
    (ha : S.vanishP D i (u a) + S.vanishQ D i (u a) = Divisor.degree D)
    (hb : S.vanishP D i (u b) + S.vanishQ D i (u b) = Divisor.degree D) :
    a = b := by
  by_contra hne
  have hEa := (S.vanishP_add_vanishQ_le hpq D i (hu_ne a) (hu_mem a)).2.2.2 ha
  have hEb := (S.vanishP_add_vanishQ_le hpq D i (hu_ne b) (hu_mem b)).2.2.2 hb
  have hdiff : (Place.orderSystem hE).LinearlyEquivalent
      ((S.vanishP D i (u a) - S.vanishP D i (u b)) • WeilDivisor.ofPoint p)
      ((S.vanishP D i (u a) - S.vanishP D i (u b)) • WeilDivisor.ofPoint q) := by
    have h1 := hEa.symm.trans hEb
    have hba : S.vanishQ D i (u b) - S.vanishQ D i (u a) =
        S.vanishP D i (u a) - S.vanishP D i (u b) := by omega
    have hsub : (S.vanishP D i (u a) - S.vanishP D i (u b)) • WeilDivisor.ofPoint p -
          (S.vanishP D i (u a) - S.vanishP D i (u b)) • WeilDivisor.ofPoint q =
        (S.vanishP D i (u a) • WeilDivisor.ofPoint p +
          S.vanishQ D i (u a) • WeilDivisor.ofPoint q) -
        (S.vanishP D i (u b) • WeilDivisor.ofPoint p +
          S.vanishQ D i (u b) • WeilDivisor.ofPoint q) := by
      conv_lhs => arg 2; rw [← hba]
      rw [sub_smul, sub_smul]; abel
    rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at h1 ⊢
    rwa [hsub]
  have hm_ne : S.vanishP D i (u a) - S.vanishP D i (u b) ≠ 0 := by
    intro h0
    have hord : p.ord (u a) = p.ord (u b) := by
      rw [S.vanishP_def, S.vanishP_def] at h0; omega
    exact hne (hu_pinj hord)
  exact hnontors _ hm_ne hdiff

/-- **Canonical Aspect Rigidity on an Elliptic Chain**:
for any genus `g ≥ 1`, any `EllipticChainSpec` with `p ≠ q` and `p - q` non-torsion, and any
canonical (Riemann–Roch) divisor `K'` of `F`, the `i`-th aspect divisor `K'^{(i)}` on `E` is
linearly equivalent to `(2i) • p + (2g - 2 - 2i) • q` for every `i : Fin g`. -/
theorem canonical_aspect_linearEquiv (S : EllipticChainSpec hE p q e g hF)
    (hg : 1 ≤ g) (hpq : p ≠ q)
    (hnontors : ∀ m : ℤ, m ≠ 0 →
      ¬ (Place.orderSystem hE).LinearlyEquivalent
          (m • WeilDivisor.ofPoint p) (m • WeilDivisor.ofPoint q))
    (K' : Divisor (LaurentSeries K) F) (hK : K'.IsRiemannRochDivisor g) :
    ∀ i : Fin g,
      (Place.orderSystem hE).LinearlyEquivalent (S.aspectDivisor K' i)
        ((2 * (i : ℤ)) • WeilDivisor.ofPoint p +
          (2 * (g : ℤ) - 2 - 2 * (i : ℤ)) • WeilDivisor.ofPoint q) := by
  classical
  have hex : IsIntegrallyClosedIn (LaurentSeries K) F := S.isIntegrallyClosedIn hg
  have hdegK : Divisor.degree K' = 2 * (g : ℤ) - 2 := hK.degree_eq hF hex
  have hdimK : Module.finrank (LaurentSeries K) (riemannRochSpace K') = g := by
    have h1 := hK.dim_eq hF hex
    simpa only [Divisor.dim_def] using h1
  have : FiniteDimensional (LaurentSeries K) (riemannRochSpace K') :=
    finiteDimensional_riemannRochSpace hF K'
  -- Step 1: On each component `i : Fin g`, pick a simultaneous `(p, q)`-adapted `K`-basis `w i`
  -- of `U_i = lead_i(L(K'))`!
  have hU_exists : ∀ i : Fin g,
      ∃ (b : Module.Basis (Fin g) (LaurentSeries K) (riemannRochSpace K'))
        (w : Fin g → E),
        (∀ a, S.ordT i (b a : F) = 0) ∧
        LinearIndependent K (fun a ↦ S.lead i (b a : F)) ∧
        LinearIndependent K w ∧
        Submodule.span K (Set.range w) =
          Submodule.span K (Set.range fun a ↦ S.lead i (b a : F)) ∧
        (∀ a, w a ∈ riemannRochSpace (S.aspectDivisor K' i)) ∧
        Function.Injective (fun a ↦ p.ord (w a)) ∧
        Function.Injective (fun a ↦ q.ord (w a)) := by
    intro i
    obtain ⟨b0, hb0_ord, hb0_lead⟩ := S.exists_adapted_basis_single (riemannRochSpace K') i
    let b : Module.Basis (Fin g) (LaurentSeries K) (riemannRochSpace K') :=
      b0.reindex (finCongr hdimK)
    have hb_ord : ∀ a : Fin g, S.ordT i (b a : F) = 0 := fun a ↦ by
      simpa [b] using hb0_ord ((finCongr hdimK).symm a)
    have hb_lead : LinearIndependent K (fun a : Fin g ↦ S.lead i (b a : F)) := by
      have : (fun a : Fin g ↦ S.lead i (b a : F)) =
          (fun a ↦ S.lead i (b0 a : F)) ∘ (finCongr hdimK).symm := funext fun a ↦ by simp [b]
      rw [this]; exact hb0_lead.comp _ (finCongr hdimK).symm.injective
    have hb_mem : ∀ a : Fin g, S.lead i (b a : F) ∈ riemannRochSpace (S.aspectDivisor K' i) :=
      fun a ↦ S.lead_mem_aspectDivisor hpq (fun h0 ↦ b.ne_zero a (Subtype.ext h0)) (b a).2 i
    obtain ⟨w, hw_li, hw_sp, hw_pinj, hw_qinj⟩ :=
      exists_simultaneous_pq_basis_E hE p q (S.aspectDivisor K' i)
        (fun a ↦ S.lead i (b a : F)) hb_lead hb_mem
    have hw_mem : ∀ a : Fin g, w a ∈ riemannRochSpace (S.aspectDivisor K' i) := fun a ↦ by
      have hsub : Submodule.span K (Set.range fun t : Fin g ↦ S.lead i (b t : F)) ≤
          riemannRochSpace (S.aspectDivisor K' i) :=
        Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hb_mem t)
      exact hsub (hw_sp ▸ Submodule.subset_span ⟨a, rfl⟩)
    exact ⟨b, w, hb_ord, hb_lead, hw_li, hw_sp, hw_mem, hw_pinj, hw_qinj⟩
  let bComp : ∀ i : Fin g, Module.Basis (Fin g) (LaurentSeries K) (riemannRochSpace K') :=
    fun i ↦ Classical.choose (hU_exists i)
  let wComp : Fin g → Fin g → E := fun i ↦ Classical.choose (Classical.choose_spec (hU_exists i))
  have hw_spec : ∀ i : Fin g,
      (∀ a, S.ordT i (bComp i a : F) = 0) ∧
      LinearIndependent K (fun a ↦ S.lead i (bComp i a : F)) ∧
      LinearIndependent K (wComp i) ∧
      Submodule.span K (Set.range (wComp i)) =
        Submodule.span K (Set.range fun a ↦ S.lead i (bComp i a : F)) ∧
      (∀ a, wComp i a ∈ riemannRochSpace (S.aspectDivisor K' i)) ∧
      Function.Injective (fun a ↦ p.ord (wComp i a)) ∧
      Function.Injective (fun a ↦ q.ord (wComp i a)) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hU_exists i))
  -- Also note: `span (lead_i (b a))` is the SAME for ANY `i`-adapted basis `b` of `L(K')`!
  have hlead_span_eq : ∀ (i : Fin g)
      (b' : Module.Basis (Fin g) (LaurentSeries K) (riemannRochSpace K')),
      LinearIndependent K (fun a ↦ S.lead i (b' a : F)) →
      Submodule.span K (Set.range fun a ↦ S.lead i (b' a : F)) =
        Submodule.span K (Set.range (wComp i)) := by
    intro i b' hb'_lead
    -- For every `x ∈ L(K') \ {0}`, `S.lead i x ∈ span (lead_i (bComp i))`!
    have hsub : Submodule.span K (Set.range fun a ↦ S.lead i (b' a : F)) ≤
        Submodule.span K (Set.range fun a ↦ S.lead i (bComp i a : F)) := by
      rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
      let x := b' a
      have hx_ne : (x : F) ≠ 0 := fun h0 ↦ b'.ne_zero a (Subtype.ext h0)
      let d := (bComp i).repr x
      have hx_eq : (x : F) = ∑ t : Fin g, d t • (bComp i t : F) := by
        have h1 := congrArg Subtype.val ((bComp i).sum_repr x)
        rw [Submodule.coe_sum] at h1; exact h1.symm
      have hord_le : ∀ t : Fin g, d t ≠ 0 → S.ordT i (x : F) ≤ (d t).order :=
        S.ordT_eq_inf_of_adapted (hw_spec i).1 (hw_spec i).2.1 hx_ne
      have hcoeff : S.lead i (x : F) =
          ∑ t : Fin g, (d t).coeff (S.ordT i (x : F)) • S.lead i (bComp i t : F) := by
        set mx := S.ordT i (x : F)
        rw [show S.lead i (x : F) = (S.eval i (x : F)).coeff mx from
          HahnSeries.leadingCoeff_eq]
        rw [hx_eq, map_sum, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Algebra.smul_def, map_mul, S.eval_scalar]
        by_cases hdt : d t = 0
        · simp [hdt]
        · have hbne : (bComp i t : F) ≠ 0 := fun h0 ↦ (bComp i).ne_zero t (Subtype.ext h0)
          have hordt : (S.eval i (bComp i t : F)).order = 0 := (hw_spec i).1 t
          have h1 := S.ordT_smul i hdt hbne
          simp only [ordT_def, Algebra.smul_def, map_mul, S.eval_scalar] at h1
          have hle := hord_le t hdt
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hprod_gt : mx <
                (laurentMap (algebraMap K E) (d t) * S.eval i (bComp i t : F)).order := by
              rw [h1, hordt, add_zero]; exact hlt
            rw [HahnSeries.coeff_eq_zero_of_lt_order hprod_gt,
              HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_smul]
          · have hprod_eq :
                (laurentMap (algebraMap K E) (d t) * S.eval i (bComp i t : F)).order =
                  mx := by
              rw [h1, hordt, add_zero, ← heq]
            rw [← hprod_eq, ← HahnSeries.leadingCoeff_eq]
            have hlm := S.lead_smul i hdt (bComp i t : F)
            simp only [lead_def, Algebra.smul_def, map_mul, S.eval_scalar] at hlm
            rw [hlm, HahnSeries.leadingCoeff_eq, ← heq, hprod_eq, Algebra.smul_def]; rfl
      change S.lead i (x : F) ∈ _
      rw [hcoeff]
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    have : FiniteDimensional K (Submodule.span K (Set.range fun a ↦ S.lead i (bComp i a : F))) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    rw [(hw_spec i).2.2.2.1]
    exact Submodule.eq_of_le_of_finrank_eq hsub (by
      rw [finrank_span_eq_card hb'_lead, finrank_span_eq_card (hw_spec i).2.1])
  -- Define `α i a := vanishP K' i (wComp i a)` and `β i a := vanishQ K' i (wComp i a)`!
  let α : Fin g → Fin g → ℤ := fun i a ↦ S.vanishP K' i (wComp i a)
  let β : Fin g → Fin g → ℤ := fun i a ↦ S.vanishQ K' i (wComp i a)
  let A : Fin g → ℤ := fun i ↦ ∑ a : Fin g, α i a
  let B : Fin g → ℤ := fun i ↦ ∑ a : Fin g, β i a
  have hα_nn : ∀ i a, 0 ≤ α i a := fun i a ↦
    (S.vanishP_add_vanishQ_le hpq K' i ((hw_spec i).2.2.1.ne_zero a) ((hw_spec i).2.2.2.2.1 a)).1
  have hβ_nn : ∀ i a, 0 ≤ β i a := fun i a ↦
    (S.vanishP_add_vanishQ_le hpq K' i ((hw_spec i).2.2.1.ne_zero a) ((hw_spec i).2.2.2.2.1 a)).2.1
  have hα_inj : ∀ i, Function.Injective (α i) := fun i a b hab ↦
    (hw_spec i).2.2.2.2.2.1 (by
      dsimp only [α] at hab; rw [S.vanishP_def, S.vanishP_def] at hab; linarith)
  have hβ_inj : ∀ i, Function.Injective (β i) := fun i a b hab ↦
    (hw_spec i).2.2.2.2.2.2 (by
      dsimp only [β] at hab; rw [S.vanishQ_def, S.vanishQ_def] at hab; linarith)
  -- Step 2: Upper bound `A i + B i ≤ g * (2g - 2) - (g - 1)` for every `i : Fin g`!
  have hAB_le : ∀ i : Fin g, A i + B i ≤ (g : ℤ) * (2 * (g : ℤ) - 2) - ((g : ℤ) - 1) := by
    intro i
    have hle_all : ∀ a : Fin g, α i a + β i a ≤ 2 * (g : ℤ) - 2 := fun a ↦ by
      rw [← hdegK]
      exact (S.vanishP_add_vanishQ_le hpq K' i ((hw_spec i).2.2.1.ne_zero a)
        ((hw_spec i).2.2.2.2.1 a)).2.2.1
    by_cases hex_tight : ∃ a0 : Fin g, α i a0 + β i a0 = 2 * (g : ℤ) - 2
    · obtain ⟨a0, ha0⟩ := hex_tight
      have hrest_le : ∀ a ∈ Finset.univ.erase a0, α i a + β i a ≤ 2 * (g : ℤ) - 3 := by
        intro a ha
        have hne_tight : α i a + β i a ≠ 2 * (g : ℤ) - 2 := fun heq ↦
          Finset.ne_of_mem_erase ha (S.at_most_one_tight hpq hnontors K' i
            (fun t ↦ (hw_spec i).2.2.1.ne_zero t) (hw_spec i).2.2.2.2.1
            (hw_spec i).2.2.2.2.2.1 (hdegK.symm ▸ heq) (hdegK.symm ▸ ha0))
        have := hle_all a; omega
      have hsum : A i + B i = ∑ a : Fin g, (α i a + β i a) := (Finset.sum_add_distrib).symm
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0), ha0]
      have h1 : ∑ a ∈ Finset.univ.erase a0, (α i a + β i a) ≤
          ∑ _a ∈ Finset.univ.erase a0, (2 * (g : ℤ) - 3) := Finset.sum_le_sum hrest_le
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin,
        nsmul_eq_mul] at h1
      have hcast : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      rw [hcast] at h1; linarith
    · push Not at hex_tight
      have hsum : A i + B i = ∑ a : Fin g, (α i a + β i a) := (Finset.sum_add_distrib).symm
      rw [hsum]
      have h1 : ∑ a : Fin g, (α i a + β i a) ≤ ∑ _a : Fin g, (2 * (g : ℤ) - 3) :=
        Finset.sum_le_sum fun a _ ↦ by have := hle_all a; have := hex_tight a; omega
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
      linarith
  -- Step 3: Node crossing lower bound `B k + A (k + 1) ≥ g * (2g - 2)`!
  have hcross_ge : ∀ (k : ℕ) (hk : k + 1 < g),
      (g : ℤ) * (2 * (g : ℤ) - 2) ≤ B ⟨k, Nat.lt_of_succ_lt hk⟩ + A ⟨k + 1, hk⟩ ∧
      (B ⟨k, Nat.lt_of_succ_lt hk⟩ + A ⟨k + 1, hk⟩ = (g : ℤ) * (2 * (g : ℤ) - 2) →
        Finset.univ.image (α ⟨k + 1, hk⟩) =
          (Finset.univ.image (β ⟨k, Nat.lt_of_succ_lt hk⟩)).image
            (fun y ↦ 2 * (g : ℤ) - 2 - y)) := by
    intro k hk
    let k0 : Fin g := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin g := ⟨k + 1, hk⟩
    obtain ⟨b0, _, hb0_l0, hb0_l1⟩ :=
      S.exists_simultaneous_adapted_basis (riemannRochSpace K') k0 k1
    let b : Module.Basis (Fin g) (LaurentSeries K) (riemannRochSpace K') :=
      b0.reindex (finCongr hdimK)
    have hb_l0 : LinearIndependent K (fun a : Fin g ↦ S.lead k0 (b a : F)) := by
      have : (fun a : Fin g ↦ S.lead k0 (b a : F)) =
          (fun a ↦ S.lead k0 (b0 a : F)) ∘ (finCongr hdimK).symm := funext fun a ↦ by simp [b]
      rw [this]; exact hb0_l0.comp _ (finCongr hdimK).symm.injective
    have hb_l1 : LinearIndependent K (fun a : Fin g ↦ S.lead k1 (b a : F)) := by
      have : (fun a : Fin g ↦ S.lead k1 (b a : F)) =
          (fun a ↦ S.lead k1 (b0 a : F)) ∘ (finCongr hdimK).symm := funext fun a ↦ by simp [b]
      rw [this]; exact hb0_l1.comp _ (finCongr hdimK).symm.injective
    have hsp0 := hlead_span_eq k0 b hb_l0
    have hsp1 := hlead_span_eq k1 b hb_l1
    have hq_le := sum_ord_le_of_place_adapted hE q (hw_spec k0).2.2.1 hb_l0 hsp0
      (hw_spec k0).2.2.2.2.2.2
    have hp_le := sum_ord_le_of_place_adapted hE p (hw_spec k1).2.2.1 hb_l1 hsp1
      (hw_spec k1).2.2.2.2.2.1
    have hβb_le : ∑ a : Fin g, S.vanishQ K' k0 (S.lead k0 (b a : F)) ≤ B k0 := by
      simp only [B, β, vanishQ_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
      linarith [hq_le.1]
    have hαb_le : ∑ a : Fin g, S.vanishP K' k1 (S.lead k1 (b a : F)) ≤ A k1 := by
      simp only [A, α, vanishP_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
      linarith [hp_le.1]
    have hnode : ∀ a : Fin g,
        2 * (g : ℤ) - 2 ≤
          S.vanishQ K' k0 (S.lead k0 (b a : F)) + S.vanishP K' k1 (S.lead k1 (b a : F)) := by
      intro a
      rw [← hdegK]
      exact S.vanish_node_jump hpq (fun h0 ↦ b.ne_zero a (Subtype.ext h0)) (b a).2 k hk
    have hsum_node : (g : ℤ) * (2 * (g : ℤ) - 2) ≤
        ∑ a : Fin g, S.vanishQ K' k0 (S.lead k0 (b a : F)) +
        ∑ a : Fin g, S.vanishP K' k1 (S.lead k1 (b a : F)) := by
      rw [← Finset.sum_add_distrib]
      calc (g : ℤ) * (2 * (g : ℤ) - 2) = ∑ _a : Fin g, (2 * (g : ℤ) - 2) := by simp; ring
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hnode a
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hβb_eq : ∑ a : Fin g, S.vanishQ K' k0 (S.lead k0 (b a : F)) = B k0 := by linarith
    have hαb_eq : ∑ a : Fin g, S.vanishP K' k1 (S.lead k1 (b a : F)) = A k1 := by linarith
    have hq_ord_eq :
        ∑ a : Fin g, q.ord (S.lead k0 (b a : F)) = ∑ a : Fin g, q.ord (wComp k0 a) := by
      simp only [B, β, vanishQ_def, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin] at hβb_eq
      linarith
    have hp_ord_eq :
        ∑ a : Fin g, p.ord (S.lead k1 (b a : F)) = ∑ a : Fin g, p.ord (wComp k1 a) := by
      simp only [A, α, vanishP_def, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin] at hαb_eq
      linarith
    have hq_img := (hq_le.2 hq_ord_eq).2
    have hp_img := (hp_le.2 hp_ord_eq).2
    have hnode_eq : ∀ a : Fin g,
        S.vanishQ K' k0 (S.lead k0 (b a : F)) + S.vanishP K' k1 (S.lead k1 (b a : F)) =
          2 * (g : ℤ) - 2 := by
      intro a
      by_contra hne_a
      have hgt : 2 * (g : ℤ) - 2 <
          S.vanishQ K' k0 (S.lead k0 (b a : F)) + S.vanishP K' k1 (S.lead k1 (b a : F)) :=
        lt_of_le_of_ne (hnode a) (Ne.symm hne_a)
      have hstrict : ∑ _t : Fin g, (2 * (g : ℤ) - 2) <
          ∑ t : Fin g, (S.vanishQ K' k0 (S.lead k0 (b t : F)) +
            S.vanishP K' k1 (S.lead k1 (b t : F))) :=
        Finset.sum_lt_sum (fun t _ ↦ hnode t) ⟨a, Finset.mem_univ a, hgt⟩
      rw [Finset.sum_add_distrib] at hstrict; simp at hstrict; linarith
    have hα_img_eq : Finset.univ.image (α k1) =
        Finset.univ.image (fun a : Fin g ↦ S.vanishP K' k1 (S.lead k1 (b a : F))) := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, α, vanishP_def]
      constructor
      · rintro ⟨a, rfl⟩
        have hmem : p.ord (wComp k1 a) ∈
            Finset.univ.image (fun t : Fin g ↦ p.ord (S.lead k1 (b t : F))) := by
          rw [hp_img]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        exact ⟨t, by rw [ht]⟩
      · rintro ⟨t, rfl⟩
        have hmem : p.ord (S.lead k1 (b t : F)) ∈
            Finset.univ.image (fun a : Fin g ↦ p.ord (wComp k1 a)) := by
          rw [← hp_img]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        exact ⟨a, by rw [ha]⟩
    have hβ_img_eq : Finset.univ.image (β k0) =
        Finset.univ.image (fun a : Fin g ↦ S.vanishQ K' k0 (S.lead k0 (b a : F))) := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, β, vanishQ_def]
      constructor
      · rintro ⟨a, rfl⟩
        have hmem : q.ord (wComp k0 a) ∈
            Finset.univ.image (fun t : Fin g ↦ q.ord (S.lead k0 (b t : F))) := by
          rw [hq_img]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        exact ⟨t, by rw [ht]⟩
      · rintro ⟨t, rfl⟩
        have hmem : q.ord (S.lead k0 (b t : F)) ∈
            Finset.univ.image (fun a : Fin g ↦ q.ord (wComp k0 a)) := by
          rw [← hq_img]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        exact ⟨a, by rw [ha]⟩
    rw [hα_img_eq, hβ_img_eq, Finset.image_image]
    refine Finset.image_congr fun a _ ↦ ?_
    have := hnode_eq a; dsimp only [Function.comp_apply]; omega
  -- Step 4: Global sum equality!
  have hA0 := two_mul_sum_ge_of_nonneg_inj (hα_nn ⟨0, hg⟩) (hα_inj ⟨0, hg⟩)
  have hBg := two_mul_sum_ge_of_nonneg_inj (hβ_nn ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩)
    (hβ_inj ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩)
  have hregroup : ∑ i : Fin g, (A i + B i) =
      A ⟨0, hg⟩ + B ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ +
      ∑ k : Fin (g - 1), (B ⟨k.1, by omega⟩ + A ⟨k.1 + 1, by omega⟩) := by
    rw [Finset.sum_add_distrib]
    have hsplitA : ∑ i : Fin g, A i =
        A ⟨0, hg⟩ + ∑ k : Fin (g - 1), A ⟨k.1 + 1, by omega⟩ := by
      have h1 : ∑ i : Fin g, A i = ∑ i : Fin ((g - 1) + 1), A ⟨i.1, by omega⟩ := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ rfl
      rw [h1, Fin.sum_univ_succ]; rfl
    have hsplitB : ∑ i : Fin g, B i =
        (∑ k : Fin (g - 1), B ⟨k.1, by omega⟩) + B ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ := by
      have h1 : ∑ i : Fin g, B i = ∑ i : Fin ((g - 1) + 1), B ⟨i.1, by omega⟩ := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ rfl
      rw [h1, Fin.sum_univ_castSucc]; rfl
    rw [hsplitA, hsplitB, Finset.sum_add_distrib]; ring
  have hupper_sum : ∑ i : Fin g, (A i + B i) ≤
      (g : ℤ) * ((g : ℤ) * (2 * (g : ℤ) - 2) - ((g : ℤ) - 1)) := by
    calc ∑ i : Fin g, (A i + B i) ≤
          ∑ _i : Fin g, ((g : ℤ) * (2 * (g : ℤ) - 2) - ((g : ℤ) - 1)) :=
          Finset.sum_le_sum fun i _ ↦ hAB_le i
      _ = _ := by simp; ring
  have hcross_sum : ((g : ℤ) - 1) * ((g : ℤ) * (2 * (g : ℤ) - 2)) ≤
      ∑ k : Fin (g - 1), (B ⟨k.1, by omega⟩ + A ⟨k.1 + 1, by omega⟩) := by
    calc ((g : ℤ) - 1) * ((g : ℤ) * (2 * (g : ℤ) - 2))
        = ∑ _k : Fin (g - 1), ((g : ℤ) * (2 * (g : ℤ) - 2)) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
          rw [this]
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ (hcross_ge k.1 (by omega)).1
  -- All inequalities are EQUALITIES!
  have hA0_eq : 2 * A ⟨0, hg⟩ = (g : ℤ) * ((g : ℤ) - 1) := by nlinarith
  have hBg_eq : 2 * B ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩ = (g : ℤ) * ((g : ℤ) - 1) := by nlinarith
  have hAB_eq : ∀ i : Fin g, A i + B i = (g : ℤ) * (2 * (g : ℤ) - 2) - ((g : ℤ) - 1) := by
    intro i
    by_contra hne_i
    have hstrict : ∑ t : Fin g, (A t + B t) <
        ∑ _t : Fin g, ((g : ℤ) * (2 * (g : ℤ) - 2) - ((g : ℤ) - 1)) :=
      Finset.sum_lt_sum (fun t _ ↦ hAB_le t) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hAB_le i) hne_i⟩
    simp at hstrict; nlinarith
  have hcross_eq : ∀ (k : ℕ) (hk : k + 1 < g),
      B ⟨k, Nat.lt_of_succ_lt hk⟩ + A ⟨k + 1, hk⟩ = (g : ℤ) * (2 * (g : ℤ) - 2) := by
    intro k hk
    by_contra hne_k
    let kf : Fin (g - 1) := ⟨k, by omega⟩
    have hstrict : ∑ _t : Fin (g - 1), ((g : ℤ) * (2 * (g : ℤ) - 2)) <
        ∑ t : Fin (g - 1), (B ⟨t.1, by omega⟩ + A ⟨t.1 + 1, by omega⟩) :=
      Finset.sum_lt_sum (fun t _ ↦ (hcross_ge t.1 (by omega)).1)
        ⟨kf, Finset.mem_univ kf, lt_of_le_of_ne (hcross_ge k hk).1 (Ne.symm hne_k)⟩
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hstrict
    have : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
    rw [this] at hstrict; nlinarith
  -- Step 5: Extract the unique tight index `aTight i` on every component `i : Fin g`!
  have htight_ex : ∀ i : Fin g, ∃ a0 : Fin g,
      α i a0 + β i a0 = 2 * (g : ℤ) - 2 ∧
      ∀ a : Fin g, a ≠ a0 → α i a + β i a = 2 * (g : ℤ) - 3 := by
    intro i
    have hle_all : ∀ a : Fin g, α i a + β i a ≤ 2 * (g : ℤ) - 2 := fun a ↦ by
      rw [← hdegK]
      exact (S.vanishP_add_vanishQ_le hpq K' i ((hw_spec i).2.2.1.ne_zero a)
        ((hw_spec i).2.2.2.2.1 a)).2.2.1
    have hex0 : ∃ a0 : Fin g, α i a0 + β i a0 = 2 * (g : ℤ) - 2 := by
      by_contra hno; push Not at hno
      have h1 : A i + B i ≤ (g : ℤ) * (2 * (g : ℤ) - 3) := by
        rw [show A i + B i = ∑ a : Fin g, (α i a + β i a) from Finset.sum_add_distrib.symm]
        calc ∑ a : Fin g, (α i a + β i a) ≤ ∑ _a : Fin g, (2 * (g : ℤ) - 3) :=
              Finset.sum_le_sum fun a _ ↦ by have := hle_all a; have := hno a; omega
          _ = _ := by simp; ring
      have := hAB_eq i; nlinarith
    obtain ⟨a0, ha0⟩ := hex0
    refine ⟨a0, ha0, fun a hne_a ↦ ?_⟩
    have hrest_le : ∀ t ∈ Finset.univ.erase a0, α i t + β i t ≤ 2 * (g : ℤ) - 3 := fun t ht ↦ by
      have hne_tight : α i t + β i t ≠ 2 * (g : ℤ) - 2 := fun heq ↦
        Finset.ne_of_mem_erase ht (S.at_most_one_tight hpq hnontors K' i
          (fun s ↦ (hw_spec i).2.2.1.ne_zero s) (hw_spec i).2.2.2.2.1
          (hw_spec i).2.2.2.2.2.1 (hdegK.symm ▸ heq) (hdegK.symm ▸ ha0))
      have := hle_all t; omega
    by_contra hne_val
    have hlt : α i a + β i a < 2 * (g : ℤ) - 3 :=
      lt_of_le_of_ne (hrest_le a (Finset.mem_erase.mpr ⟨hne_a, Finset.mem_univ a⟩)) hne_val
    have hstrict : ∑ t ∈ Finset.univ.erase a0, (α i t + β i t) <
        ∑ _t ∈ Finset.univ.erase a0, (2 * (g : ℤ) - 3) :=
      Finset.sum_lt_sum hrest_le ⟨a, Finset.mem_erase.mpr ⟨hne_a, Finset.mem_univ a⟩, hlt⟩
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin,
      nsmul_eq_mul] at hstrict
    have hcast : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
    rw [hcast] at hstrict
    have hsum : A i + B i = α i a0 + β i a0 + ∑ t ∈ Finset.univ.erase a0, (α i t + β i t) := by
      change (∑ t, α i t) + (∑ t, β i t) = _
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have := hAB_eq i; linarith
  let aTight : Fin g → Fin g := fun i ↦ Classical.choose (htight_ex i)
  have haTight_eq : ∀ i : Fin g, α i (aTight i) + β i (aTight i) = 2 * (g : ℤ) - 2 :=
    fun i ↦ (Classical.choose_spec (htight_ex i)).1
  have haTight_rest : ∀ i a : Fin g, a ≠ aTight i → α i a + β i a = 2 * (g : ℤ) - 3 :=
    fun i ↦ (Classical.choose_spec (htight_ex i)).2
  -- Step 6: Apply `particle_freezing` to `S_k` and `x_k := α k (aTight k)`.
  let Sk : Fin g → Finset ℤ := fun k ↦ Finset.univ.image (α k)
  let xk : Fin g → ℤ := fun k ↦ α k (aTight k)
  have hx_eq : ∀ k : Fin g, xk k = 2 * (k : ℤ) := by
    refine particle_freezing hg Sk xk ?_ ?_ ?_ ?_ ?_
    · intro k; rw [Finset.card_image_of_injective _ (hα_inj k), Finset.card_fin]
    · exact hA0.2 hA0_eq
    · intro k; exact Finset.mem_image.mpr ⟨aTight k, Finset.mem_univ _, rfl⟩
    · intro k hk
      let k0 : Fin g := ⟨k, Nat.lt_of_succ_lt hk⟩
      have h1 := (hcross_ge k hk).2 (hcross_eq k hk)
      dsimp only [Sk, xk]; rw [h1]
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        by_cases ha : a = aTight k0
        · subst ha; left; have h1 := haTight_eq k0; change _ = α k0 (aTight k0); linarith
        · right; refine ⟨α k0 a, ⟨fun h ↦ ha (hα_inj k0 h), ⟨a, rfl⟩⟩, ?_⟩
          have h1 := haTight_rest k0 a ha; linarith
      · rintro (rfl | ⟨_, ⟨hne, ⟨a, rfl⟩⟩, rfl⟩)
        · refine ⟨β k0 (aTight k0), ⟨aTight k0, rfl⟩, ?_⟩
          have h1 := haTight_eq k0; change 2 * (g : ℤ) - 2 - β k0 (aTight k0) = α k0 (aTight k0)
          linarith
        · have ha : a ≠ aTight k0 := fun h ↦ hne (h ▸ rfl)
          refine ⟨β k0 a, ⟨a, rfl⟩, ?_⟩
          have h1 := haTight_rest k0 a ha; linarith
    · let kg : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
      have hBg_img : Finset.univ.image (β kg) = (Finset.range g).image (fun m : ℕ ↦ (m : ℤ)) :=
        hBg.2 hBg_eq
      have hmem_b0 : β kg (aTight kg) ∈ (Finset.range g).image (fun m : ℕ ↦ (m : ℤ)) := by
        rw [← hBg_img]; exact Finset.mem_image.mpr ⟨aTight kg, Finset.mem_univ _, rfl⟩
      obtain ⟨m0, hm0_rng, hm0_eq⟩ := Finset.mem_image.mp hmem_b0
      refine ⟨⟨m0, Finset.mem_range.mp hm0_rng⟩, ?_, ?_⟩
      · dsimp only [xk]; have h1 := haTight_eq kg
        change α kg (aTight kg) = 2 * (g : ℤ) - 2 - (m0 : ℤ)
        linarith
      · ext z; simp only [Sk, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨a, rfl⟩
          by_cases ha : a = aTight kg
          · subst ha; left; have h1 := haTight_eq kg
            change α kg (aTight kg) = 2 * (g : ℤ) - 2 - (m0 : ℤ); linarith
          · right
            have hmem_ba : β kg a ∈ (Finset.range g).image (fun m : ℕ ↦ (m : ℤ)) := by
              rw [← hBg_img]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
            obtain ⟨m, hm_rng, hm_eq⟩ := Finset.mem_image.mp hmem_ba
            refine ⟨⟨m, Finset.mem_range.mp hm_rng⟩, ⟨?_, trivial⟩, ?_⟩
            · intro h; have hm_eq' : m = m0 := congrArg Fin.val h
              exact ha (hβ_inj kg (by linarith [show (m : ℤ) = (m0 : ℤ) by exact_mod_cast hm_eq']))
            · have h1 := haTight_rest kg a ha
              change 2 * (g : ℤ) - 3 - (m : ℤ) = α kg a; linarith
        · rintro (rfl | ⟨j, hj_ne, rfl⟩)
          · refine ⟨aTight kg, ?_⟩; have h1 := haTight_eq kg
            change α kg (aTight kg) = 2 * (g : ℤ) - 2 - (m0 : ℤ); linarith
          · have hmem_j : (j : ℤ) ∈ Finset.univ.image (β kg) := by
              rw [hBg_img]; exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
            obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hmem_j
            have ha_ne : a ≠ aTight kg := fun h ↦ hj_ne.1 (Fin.ext (by
              have hzm : (j.1 : ℤ) = (m0 : ℤ) := by rw [← ha_eq, h, ← hm0_eq]
              exact Int.ofNat.inj hzm))
            refine ⟨a, ?_⟩; have h1 := haTight_rest kg a ha_ne
            change α kg a = 2 * (g : ℤ) - 3 - (j : ℤ); linarith
  -- Step 7: Apply `linearEquiv_of_vanishP_add_vanishQ_eq_deg` to `wComp i (aTight i)`!
  intro i
  have hα_val : S.vanishP K' i (wComp i (aTight i)) = 2 * (i : ℤ) := hx_eq i
  have hβ_val : S.vanishQ K' i (wComp i (aTight i)) = 2 * (g : ℤ) - 2 - 2 * (i : ℤ) := by
    have := haTight_eq i; dsimp only [α, β] at this; omega
  have hlin := (S.vanishP_add_vanishQ_le hpq K' i
    ((hw_spec i).2.2.1.ne_zero (aTight i)) ((hw_spec i).2.2.2.2.1 (aTight i))).2.2.2
    (by rw [hdegK]; exact haTight_eq i)
  rwa [hα_val, hβ_val] at hlin

end CanonicalAspectRigidity

end EllipticChainSpec

end AlgebraicGeometry
