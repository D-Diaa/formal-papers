module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Graded Bilinear Spaces, Hard Lefschetz, and Hodge--Riemann Relations

Real finite-dimensional Hodge theory for graded bilinear spaces, supporting the
Elias--Williamson proof of Soergel's conjecture and Kazhdan--Lusztig positivity:
1. Signature additivity on orthogonal direct sums, orthonormal bases for positive-definite forms,
   and trace equals rank for idempotent endomorphisms.
2. Openness of nondegeneracy and continuity of `sigPos` along continuous families of symmetric
   bilinear forms.
3. Graded bilinear spaces (`GradedBilin`), Lefschetz operators (`IsLefschetzOp`), Hard Lefschetz
   (`IsHardLefschetz`), primitive subspaces (`primSub`), and Hodge--Riemann bilinear relations
   (`IsHodgeRiemann`).
4. Lefschetz decomposition, signature characterization of `IsHodgeRiemann`, continuity transport
   along `[0, 1]`, orthogonal summand inheritance, and transport across graded isometries.
-/

@[expose] public section

open Finset Module QuadraticMap

namespace SoergelKL

/-! ### 1. Signature, Orthonormal Bases, and Idempotent Traces -/

section BilinToolbox

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radical_toQuadraticMap_eq_ker (B : LinearMap.BilinForm ℝ E)
    (hB : LinearMap.BilinForm.IsSymm B) :
    B.toQuadraticMap.radical = LinearMap.ker B := by
  have hassoc : QuadraticMap.associated (R := ℝ) B.toQuadraticMap = B :=
    QuadraticMap.associated_left_inverse ℝ (fun x y ↦ hB.eq x y)
  rw [QuadraticMap.radical_eq_ker_associated, hassoc]

omit [FiniteDimensional ℝ E] in
private lemma separatingLeft_iff_radical_eq_bot (B : LinearMap.BilinForm ℝ E)
    (hB : LinearMap.BilinForm.IsSymm B) :
    B.SeparatingLeft ↔ B.toQuadraticMap.radical = ⊥ := by
  rw [radical_toQuadraticMap_eq_ker B hB, LinearMap.separatingLeft_iff_ker_eq_bot]

theorem sigPos_add_sigNeg_of_separatingLeft (B : LinearMap.BilinForm ℝ E)
    (hB : LinearMap.BilinForm.IsSymm B) (hsep : B.SeparatingLeft) :
    sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ E := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rw [(separatingLeft_iff_radical_eq_bot B hB).mp hsep, finrank_bot, add_zero] at h
  exact h

theorem posDef_iff_sigPos_eq_finrank (Q : QuadraticForm ℝ E) :
    Q.PosDef ↔ sigPos Q = Module.finrank ℝ E := by
  constructor
  · intro hQ
    apply le_antisymm (sigPos_le_finrank Q)
    have htop : (Q.restrict (⊤ : Submodule ℝ E)).PosDef := by
      intro x hx
      rw [QuadraticMap.restrict_apply]
      exact hQ x.1 (fun h0 ↦ hx (Subtype.ext h0))
    simpa [finrank_top] using le_sigPos_of_posDef Q htop
  · intro hsig
    obtain ⟨V, hVdim, hVpd⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (hVdim.trans hsig)
    intro x hx
    have hxV : x ∈ V := htop ▸ Submodule.mem_top
    simpa [QuadraticMap.restrict_apply] using
      hVpd ⟨x, hxV⟩ (fun h0 ↦ hx (congrArg Subtype.val h0))

theorem negDef_iff_sigNeg_eq_finrank (Q : QuadraticForm ℝ E) :
    (-Q).PosDef ↔ sigNeg Q = Module.finrank ℝ E := by
  rw [← sigPos_neg]
  exact posDef_iff_sigPos_eq_finrank (-Q)

theorem sigPos_smul_pos (Q : QuadraticForm ℝ E) {c : ℝ} (hc : 0 < c) :
    sigPos (c • Q) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨V, hVdim, hVpd⟩ := exists_finrank_eq_sigPos_and_posDef (c • Q)
    rw [← hVdim]
    refine le_sigPos_of_posDef Q fun x hx ↦ ?_
    have h := hVpd x hx
    simp only [QuadraticMap.restrict_apply, smul_apply, smul_eq_mul] at h ⊢
    exact pos_of_mul_pos_right h (le_of_lt hc)
  · obtain ⟨V, hVdim, hVpd⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hVdim]
    refine le_sigPos_of_posDef (c • Q) fun x hx ↦ ?_
    have h := hVpd x hx
    simp only [QuadraticMap.restrict_apply, smul_apply, smul_eq_mul] at h ⊢
    exact mul_pos hc h

theorem sigPos_smul_neg (Q : QuadraticForm ℝ E) {c : ℝ} (hc : c < 0) :
    sigPos (c • Q) = sigNeg Q := by
  have h : c • Q = (-c) • (-Q) := by ext x; simp
  rw [h, sigPos_smul_pos (-Q) (neg_pos.mpr hc), sigPos_neg]

theorem sigPos_restrict_le_of_ortho {B : LinearMap.BilinForm ℝ E}
    (hB : LinearMap.BilinForm.IsSymm B) {U V : Submodule ℝ E} (hdisj : Disjoint U V)
    (hortho : ∀ u ∈ U, ∀ v ∈ V, B u v = 0) :
    sigPos (B.toQuadraticMap.restrict U) + sigPos (B.toQuadraticMap.restrict V) ≤
      sigPos B.toQuadraticMap := by
  obtain ⟨Up, hUpdim, hUppd⟩ :=
    exists_finrank_eq_sigPos_and_posDef (B.toQuadraticMap.restrict U)
  obtain ⟨Vp, hVpdim, hVppd⟩ :=
    exists_finrank_eq_sigPos_and_posDef (B.toQuadraticMap.restrict V)
  let U' : Submodule ℝ E := Up.map U.subtype
  let V' : Submodule ℝ E := Vp.map V.subtype
  have hU'dim : Module.finrank ℝ U' = Module.finrank ℝ Up :=
    Submodule.finrank_map_subtype_eq U Up
  have hV'dim : Module.finrank ℝ V' = Module.finrank ℝ Vp :=
    Submodule.finrank_map_subtype_eq V Vp
  have hdisj' : Disjoint U' V' :=
    hdisj.mono (Submodule.map_subtype_le U Up) (Submodule.map_subtype_le V Vp)
  have hdim : Module.finrank ℝ (U' ⊔ V' : Submodule ℝ E) =
      Module.finrank ℝ Up + Module.finrank ℝ Vp := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U' V'
    rw [hdisj'.eq_bot, finrank_bot, add_zero, hU'dim, hV'dim] at this
    exact this
  rw [← hUpdim, ← hVpdim, ← hdim]
  refine le_sigPos_of_posDef B.toQuadraticMap fun ⟨x, hx⟩ hne ↦ ?_
  rw [Submodule.mem_sup] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  obtain ⟨⟨u0, hu0U⟩, hu0Up, rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨⟨v0, hv0V⟩, hv0Vp, rfl⟩ := Submodule.mem_map.mp hv
  change 0 < B.toQuadraticMap (u0 + v0)
  have hexp : B.toQuadraticMap (u0 + v0) = B.toQuadraticMap u0 + B.toQuadraticMap v0 := by
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
    rw [hortho u0 hu0U v0 hv0V, hB.eq v0 u0, hortho u0 hu0U v0 hv0V]
    ring
  rw [hexp]
  have hu_nn : 0 ≤ B.toQuadraticMap u0 := by
    by_cases h0 : u0 = 0
    · simp [h0]
    · exact le_of_lt
        (hUppd ⟨⟨u0, hu0U⟩, hu0Up⟩ (fun h ↦ h0 (congrArg (fun z ↦ z.1.1) h)))
  have hv_nn : 0 ≤ B.toQuadraticMap v0 := by
    by_cases h0 : v0 = 0
    · simp [h0]
    · exact le_of_lt
        (hVppd ⟨⟨v0, hv0V⟩, hv0Vp⟩ (fun h ↦ h0 (congrArg (fun z ↦ z.1.1) h)))
  by_cases hu0 : u0 = 0
  · subst hu0
    have hv0 : v0 ≠ 0 := fun hv0 ↦ hne (Subtype.ext (by simp [hv0]))
    have hpos : 0 < B.toQuadraticMap v0 :=
      hVppd ⟨⟨v0, hv0V⟩, hv0Vp⟩ (fun h ↦ hv0 (congrArg (fun z ↦ z.1.1) h))
    simpa using hpos
  · have hpos : 0 < B.toQuadraticMap u0 :=
      hUppd ⟨⟨u0, hu0U⟩, hu0Up⟩ (fun h ↦ hu0 (congrArg (fun z ↦ z.1.1) h))
    linarith

theorem sigPos_add_of_isCompl_ortho {B : LinearMap.BilinForm ℝ E}
    (hB : LinearMap.BilinForm.IsSymm B) {U V : Submodule ℝ E} (hcompl : IsCompl U V)
    (hortho : ∀ u ∈ U, ∀ v ∈ V, B u v = 0) :
    sigPos (B.toQuadraticMap.restrict U) + sigPos (B.toQuadraticMap.restrict V) =
      sigPos B.toQuadraticMap ∧
    sigNeg (B.toQuadraticMap.restrict U) + sigNeg (B.toQuadraticMap.restrict V) =
      sigNeg B.toQuadraticMap := by
  have hpos : sigPos (B.toQuadraticMap.restrict U) + sigPos (B.toQuadraticMap.restrict V) ≤
      sigPos B.toQuadraticMap :=
    sigPos_restrict_le_of_ortho hB hcompl.disjoint hortho
  have hneg : sigNeg (B.toQuadraticMap.restrict U) + sigNeg (B.toQuadraticMap.restrict V) ≤
      sigNeg B.toQuadraticMap := by
    have h1 := sigPos_restrict_le_of_ortho (B := -B) hB.neg hcompl.disjoint
      (fun u hu v hv ↦ by simp [hortho u hu v hv])
    have hU : (-B).toQuadraticMap.restrict U = -(B.toQuadraticMap.restrict U) := by
      ext x; rfl
    have hV : (-B).toQuadraticMap.restrict V = -(B.toQuadraticMap.restrict V) := by
      ext x; rfl
    rw [hU, hV, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg, sigPos_neg, sigPos_neg] at h1
    exact h1
  have hrad : Module.finrank ℝ (B.toQuadraticMap.restrict U).radical +
      Module.finrank ℝ (B.toQuadraticMap.restrict V).radical ≤
      Module.finrank ℝ B.toQuadraticMap.radical := by
    let RU := (B.toQuadraticMap.restrict U).radical.map U.subtype
    let RV := (B.toQuadraticMap.restrict V).radical.map V.subtype
    have hdisjR : Disjoint RU RV :=
      hcompl.disjoint.mono (Submodule.map_subtype_le U _) (Submodule.map_subtype_le V _)
    have hRUle : RU ≤ B.toQuadraticMap.radical := by
      rintro _ ⟨⟨u, huU⟩, huR, rfl⟩
      rw [radical_toQuadraticMap_eq_ker B hB, LinearMap.mem_ker]
      ext x
      have hx : x ∈ U ⊔ V := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hx
      simp only [Submodule.coe_subtype, map_add, LinearMap.zero_apply]
      rw [hortho u huU v' hv', add_zero]
      have hker : (⟨u, huU⟩ : U) ∈ LinearMap.ker (LinearMap.BilinForm.restrict B U) := by
        rw [← radical_toQuadraticMap_eq_ker (LinearMap.BilinForm.restrict B U) (hB.restrict U)]
        exact huR
      simpa using congrArg (fun f ↦ f ⟨u', hu'⟩) (LinearMap.mem_ker.mp hker)
    have hRVle : RV ≤ B.toQuadraticMap.radical := by
      rintro _ ⟨⟨v, hvV⟩, hvR, rfl⟩
      rw [radical_toQuadraticMap_eq_ker B hB, LinearMap.mem_ker]
      ext x
      have hx : x ∈ U ⊔ V := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hx
      simp only [Submodule.coe_subtype, map_add, LinearMap.zero_apply]
      rw [hB.eq v u', hortho u' hu' v hvV, zero_add]
      have hker : (⟨v, hvV⟩ : V) ∈ LinearMap.ker (LinearMap.BilinForm.restrict B V) := by
        rw [← radical_toQuadraticMap_eq_ker (LinearMap.BilinForm.restrict B V) (hB.restrict V)]
        exact hvR
      simpa using congrArg (fun f ↦ f ⟨v', hv'⟩) (LinearMap.mem_ker.mp hker)
    have hle : RU ⊔ RV ≤ B.toQuadraticMap.radical := sup_le hRUle hRVle
    have hdim : Module.finrank ℝ (RU ⊔ RV : Submodule ℝ E) =
        Module.finrank ℝ (B.toQuadraticMap.restrict U).radical +
          Module.finrank ℝ (B.toQuadraticMap.restrict V).radical := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq RU RV
      rw [hdisjR.eq_bot, finrank_bot, add_zero,
        Submodule.finrank_map_subtype_eq U _,
        Submodule.finrank_map_subtype_eq V _] at hsup
      exact hsup
    rw [← hdim]
    exact Submodule.finrank_mono hle
  have hsumU := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap.restrict U)
  have hsumV := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap.restrict V)
  have hsumE := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  have htot := Submodule.finrank_add_eq_of_isCompl hcompl
  omega

omit [FiniteDimensional ℝ E] in
private lemma sigPos_of_equiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Q : QuadraticForm ℝ E} {Q' : QuadraticForm ℝ F} (e : E ≃ₗ[ℝ] F)
    (he : ∀ x, Q' (e x) = Q x) :
    sigPos Q = sigPos Q' :=
  QuadraticMap.Equivalent.sigPos_eq ⟨⟨e, he⟩⟩

/-- A positive-definite symmetric real bilinear form admits an orthonormal basis. -/
theorem exists_orthonormal_basis_of_posDef (B : LinearMap.BilinForm ℝ E)
    (hB : LinearMap.BilinForm.IsSymm B) (hpd : B.toQuadraticMap.PosDef) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  have hassoc : QuadraticMap.associated (R := ℝ) B.toQuadraticMap = B :=
    QuadraticMap.associated_left_inverse ℝ (fun x y ↦ hB.eq x y)
  have hsep : (QuadraticMap.associated (R := ℝ) B.toQuadraticMap).SeparatingLeft := by
    rw [hassoc, separatingLeft_iff_radical_eq_bot B hB, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hne
    have hker : B x x = 0 := by
      rw [radical_toQuadraticMap_eq_ker B hB, LinearMap.mem_ker] at hx
      exact congrArg (fun f ↦ f x) hx
    exact (ne_of_gt (hpd x hne)) hker
  obtain ⟨w, hw, ⟨e⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared B.toQuadraticMap hsep
  have hw_one : ∀ i, w i = 1 := by
    intro i
    rcases hw i with hneg | hone
    · exfalso
      let x := e.symm (Pi.single i (1 : ℝ))
      have hx : x ≠ 0 := by
        intro h0
        have := e.symm.injective (h0.trans (map_zero e.symm).symm)
        have h1 := congrFun this i
        simp at h1
      have hpos : 0 < B.toQuadraticMap x := hpd x hx
      have heval : B.toQuadraticMap x = w i := by
        have hmap := e.map_app x
        rw [e.apply_symm_apply] at hmap
        rw [← hmap, QuadraticMap.weightedSumSquares_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    · exact hone
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (Pi.basisFun ℝ (Fin (Module.finrank ℝ E))).map e.symm.toLinearEquiv
  refine ⟨b, fun i j ↦ ?_⟩
  have hpol : ∀ u v : E, 2 * B u v = B.toQuadraticMap (u + v) -
      B.toQuadraticMap u - B.toQuadraticMap v := by
    intro u v
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
    rw [hB.eq v u]; ring
  have hQ : ∀ u : E, B.toQuadraticMap u = ∑ k : Fin (Module.finrank ℝ E), (e u k) ^ 2 := by
    intro u
    rw [← e.map_app u, QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hw_one k, one_smul, _root_.sq]
  have hbe : ∀ k, e (b k) = Pi.single k (1 : ℝ) := fun k ↦ by
    have hbk : b k = e.symm (Pi.single k (1 : ℝ)) := by
      simp [b, Module.Basis.map_apply, Pi.basisFun_apply]
    rw [hbk]
    exact e.apply_symm_apply _
  have h2 := hpol (b i) (b j)
  rw [hQ (b i + b j), hQ (b i), hQ (b j)] at h2
  simp only [map_add, hbe, Pi.add_apply] at h2
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hsum1 : ∑ k : Fin (Module.finrank ℝ E), ((Pi.single i (1 : ℝ) : _ → ℝ) k) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : ∑ k : Fin (Module.finrank ℝ E),
        ((Pi.single i (1 : ℝ) : _ → ℝ) k + (Pi.single i (1 : ℝ) : _ → ℝ) k) ^ 2 = 4 := by
      rw [Finset.sum_eq_single i]
      · norm_num
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  · rw [ite_eq_right hij]
    have hsum_add : ∑ k : Fin (Module.finrank ℝ E),
        ((Pi.single i (1 : ℝ) : _ → ℝ) k + (Pi.single j (1 : ℝ) : _ → ℝ) k) ^ 2 =
        ∑ k : Fin (Module.finrank ℝ E), ((Pi.single i (1 : ℝ) : _ → ℝ) k) ^ 2 +
        ∑ k : Fin (Module.finrank ℝ E), ((Pi.single j (1 : ℝ) : _ → ℝ) k) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hki]
    linarith

/-- For an idempotent endomorphism `e` of a finite-dimensional real space, its trace equals the
dimension of its range. -/
theorem trace_eq_finrank_range_of_isIdempotentElem (e : Module.End ℝ E) (he : e * e = e) :
    LinearMap.trace ℝ E e = (Module.finrank ℝ (LinearMap.range e) : ℝ) := by
  have hproj : LinearMap.IsProj (LinearMap.range e) e :=
    ⟨fun x ↦ LinearMap.mem_range_self e x, fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun f : Module.End ℝ E ↦ f y) he⟩
  exact hproj.trace

end BilinToolbox

/-! ### 2. Openness of Nondegeneracy and Continuity of Signature -/

section SignatureContinuity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert i s hi ih =>
    have hrew : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := funext fun a ↦ Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : ℝ)) S)
  | insert i s hi ih =>
    have hrew : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := funext fun a ↦ Finset.sum_insert hi
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Openness of `PosDef` for a continuous family of symmetric bilinear forms on a subspace. -/
private lemma posDef_eventually_of_continuousAt {B : ℝ → LinearMap.BilinForm ℝ E} {t₀ : ℝ}
    (hcont : ∀ x y : E, ContinuousAt (fun t ↦ B t x y) t₀)
    {V : Submodule ℝ E} (hpd : ((B t₀).toQuadraticMap.restrict V).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t₀| < δ → ((B t).toQuadraticMap.restrict V).PosDef := by
  let d := Module.finrank ℝ V
  let b : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  by_cases hd : d = 0
  · refine ⟨1, zero_lt_one, fun t _ x hx ↦ ?_⟩
    exfalso
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    exact hx (Subsingleton.elim x 0)
  let S : Set (Fin d → ℝ) := {c | ∑ i : Fin d, c i ^ 2 = 1}
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    intro c hc i _
    have hsum1 : ∑ j : Fin d, c j ^ 2 = 1 := hc
    have hle : c i ^ 2 ≤ 1 := by
      have h1 : c i ^ 2 ≤ ∑ j : Fin d, c j ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ c j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_sum_finset Finset.univ _ fun i _ ↦ (continuous_apply i).pow 2)
      continuous_const
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    refine ⟨Pi.single i0 (1 : ℝ), ?_⟩
    change ∑ j : Fin d, ((Pi.single i0 (1 : ℝ) : Fin d → ℝ) j) ^ 2 = 1
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i0) hi
  let evalQ : ℝ → (Fin d → ℝ) → ℝ := fun t c ↦
    ∑ i : Fin d, ∑ j : Fin d, c i * c j * B t (b i).1 (b j).1
  have hevalQ_eq : ∀ t (c : Fin d → ℝ),
      evalQ t c = (B t).toQuadraticMap (∑ i : Fin d, c i • (b i).1) := by
    intro t c
    simp only [evalQ, LinearMap.BilinMap.toQuadraticMap_apply, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcont_c : Continuous (evalQ t₀) :=
    continuous_sum_finset Finset.univ _ fun i _ ↦
      continuous_sum_finset Finset.univ _ fun j _ ↦
        ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
  obtain ⟨c₀, hc₀S, hc₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hcont_c.continuousOn
  have hm_pos : 0 < evalQ t₀ c₀ := by
    rw [hevalQ_eq]
    have hv_ne : (∑ i : Fin d, c₀ i • b i) ≠ 0 := by
      intro h0
      have hcoord : ∀ i, c₀ i = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent c₀ h0
      have hsum : ∑ i : Fin d, c₀ i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hcoord i]
      have h10 : (1 : ℝ) = 0 := hc₀S.symm.trans hsum
      norm_num at h10
    have hval : (∑ i : Fin d, c₀ i • b i).1 = ∑ i : Fin d, c₀ i • (b i).1 := by simp
    rw [← hval]
    exact hpd _ hv_ne
  let m : ℝ := evalQ t₀ c₀
  let N : ℝ := (d : ℝ) * (d : ℝ)
  have hN_pos : 0 < N := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    exact mul_pos hd_pos hd_pos
  have hpair_cont : ∀ p : Fin d × Fin d,
      ∃ δ > 0, ∀ t, |t - t₀| < δ →
        |B t (b p.1).1 (b p.2).1 - B t₀ (b p.1).1 (b p.2).1| < m / N := by
    intro p
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (hcont (b p.1).1 (b p.2).1) (m / N) (div_pos hm_pos hN_pos)
    exact ⟨δ, hδ, fun t ht ↦ by
      simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using ht)⟩
  choose δp hδp_pos hδp_bound using hpair_cont
  let U : Finset (Fin d × Fin d) := Finset.univ
  have hU_ne : U.Nonempty := ⟨(⟨0, Nat.pos_of_ne_zero hd⟩, ⟨0, Nat.pos_of_ne_zero hd⟩),
    Finset.mem_univ _⟩
  let δ : ℝ := U.inf' hU_ne δp
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hU_ne).mpr fun p _ ↦ hδp_pos p
  refine ⟨δ, hδ_pos, fun t ht x hx ↦ ?_⟩
  let c : Fin d → ℝ := fun i ↦ b.repr x i
  have hnorm_pos : 0 < ∑ i : Fin d, c i ^ 2 := by
    have hne : ∃ i, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply b.repr.injective
      ext i; simp [c, hall i]
    obtain ⟨i, hi⟩ := hne
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let r : ℝ := Real.sqrt (∑ i : Fin d, c i ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  let u : Fin d → ℝ := fun i ↦ c i / r
  have huS : u ∈ S := by
    change ∑ i : Fin d, (c i / r) ^ 2 = 1
    have hsq : ∑ i : Fin d, (c i / r) ^ 2 = (∑ i : Fin d, c i ^ 2) / r ^ 2 := by
      simp_rw [div_pow, div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [hsq, Real.sq_sqrt (le_of_lt hnorm_pos), div_self (ne_of_gt hnorm_pos)]
  have hdiff : |evalQ t u - evalQ t₀ u| < m := by
    have hrew : evalQ t u - evalQ t₀ u =
        ∑ i : Fin d, ∑ j : Fin d, u i * u j * (B t (b i).1 (b j).1 - B t₀ (b i).1 (b j).1) := by
      simp only [evalQ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hrew]
    calc
      |∑ i : Fin d, ∑ j : Fin d, u i * u j * (B t (b i).1 (b j).1 - B t₀ (b i).1 (b j).1)|
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              |u i * u j * (B t (b i).1 (b j).1 - B t₀ (b i).1 (b j).1)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _i : Fin d, ∑ _j : Fin d, m / N := by
            have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
            refine Finset.sum_lt_sum_of_nonempty hd_ne fun i _ ↦ ?_
            refine Finset.sum_lt_sum_of_nonempty hd_ne fun j _ ↦ ?_
            have hui : |u i| ≤ 1 := abs_le.mpr (hS_sub huS i trivial)
            have huj : |u j| ≤ 1 := abs_le.mpr (hS_sub huS j trivial)
            have hmul_le : |u i * u j| ≤ 1 := by
              rw [abs_mul]
              calc |u i| * |u j| ≤ 1 * 1 := mul_le_mul hui huj (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have hlt : |B t (b i).1 (b j).1 - B t₀ (b i).1 (b j).1| < m / N :=
              hδp_bound (i, j) t (lt_of_lt_of_le ht (Finset.inf'_le _ (Finset.mem_univ (i, j))))
            rw [abs_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hmul_le) hlt
      _ = m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
            field_simp [hd_ne]
  have hu_pos : 0 < evalQ t u := by
    have hmin : m ≤ evalQ t₀ u := hc₀min huS
    linarith [(abs_sub_lt_iff.mp hdiff).2]
  have hx_eq : x.1 = r • ∑ i : Fin d, u i • (b i).1 := by
    have hx_sum : x = ∑ i : Fin d, c i • b i := (b.sum_repr x).symm
    conv_lhs => rw [hx_sum]
    rw [Submodule.coe_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Submodule.coe_smul, smul_smul, u]
    congr 1
    field_simp [ne_of_gt hr_pos]
  rw [QuadraticMap.restrict_apply, hx_eq, QuadraticMap.map_smul, ← hevalQ_eq]
  exact mul_pos (mul_pos hr_pos hr_pos) hu_pos

/-- Local constancy of nondegeneracy and signature for a continuous family of symmetric bilinear
forms. -/
theorem exists_pos_forall_sigPos_eq {B : ℝ → LinearMap.BilinForm ℝ E} {t₀ : ℝ}
    (hsymm : ∀ t, LinearMap.BilinForm.IsSymm (B t))
    (hcont : ∀ x y : E, ContinuousAt (fun t ↦ B t x y) t₀)
    (hsep : (B t₀).SeparatingLeft) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t₀| < δ →
      (B t).SeparatingLeft ∧ sigPos (B t).toQuadraticMap = sigPos (B t₀).toQuadraticMap := by
  obtain ⟨Vp, hVpdim, hVppd⟩ := exists_finrank_eq_sigPos_and_posDef (B t₀).toQuadraticMap
  obtain ⟨Vn, hVndim, hVnpd⟩ := exists_finrank_eq_sigNeg_and_negDef (B t₀).toQuadraticMap
  obtain ⟨δ₁, hδ₁, hpd₁⟩ := posDef_eventually_of_continuousAt hcont hVppd
  have hneg_cont : ∀ x y : E, ContinuousAt (fun t ↦ (-B t) x y) t₀ := fun x y ↦ by
    simpa using (hcont x y).neg
  have hVnpd' : (((-B t₀).toQuadraticMap).restrict Vn).PosDef := by
    simpa [LinearMap.BilinMap.toQuadraticMap_neg] using hVnpd
  obtain ⟨δ₂, hδ₂, hpd₂⟩ := posDef_eventually_of_continuousAt hneg_cont hVnpd'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have ht1 : |t - t₀| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t - t₀| < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have hle_pos : sigPos (B t₀).toQuadraticMap ≤ sigPos (B t).toQuadraticMap := by
    rw [← hVpdim]
    exact le_sigPos_of_posDef (B t).toQuadraticMap (hpd₁ t ht1)
  have hle_neg : sigNeg (B t₀).toQuadraticMap ≤ sigNeg (B t).toQuadraticMap := by
    rw [← hVndim]
    have h' : ((-(B t).toQuadraticMap).restrict Vn).PosDef := by
      simpa [LinearMap.BilinMap.toQuadraticMap_neg] using hpd₂ t ht2
    exact le_sigNeg_of_negDef (B t).toQuadraticMap h'
  have hsum0 := sigPos_add_sigNeg_of_separatingLeft (B t₀) (hsymm t₀) hsep
  have hsumt := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B t).toQuadraticMap)
  have hrad0 : Module.finrank ℝ (B t).toQuadraticMap.radical = 0 := by omega
  have hsep_t : (B t).SeparatingLeft := by
    rw [separatingLeft_iff_radical_eq_bot (B t) (hsymm t)]
    exact Submodule.finrank_eq_zero.mp hrad0
  exact ⟨hsep_t, by omega⟩

/-- **Signature Continuity on `[0, 1]`**: a continuous family of nondegenerate symmetric real
bilinear forms on `[0, 1]` has constant positive signature. -/
theorem sigPos_eq_of_continuousOn_Icc {B : ℝ → LinearMap.BilinForm ℝ E}
    (hsymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, LinearMap.BilinForm.IsSymm (B t))
    (hcont : ∀ x y : E, ContinuousOn (fun t ↦ B t x y) (Set.Icc (0 : ℝ) 1))
    (hsep : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B t).SeparatingLeft) :
    sigPos (B 1).toQuadraticMap = sigPos (B 0).toQuadraticMap := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let B' : ℝ → LinearMap.BilinForm ℝ E := fun t ↦ B (clamp t)
  have hsymm' : ∀ t, LinearMap.BilinForm.IsSymm (B' t) := fun t ↦ hsymm _ (hclamp_mem t)
  have hsep' : ∀ t, (B' t).SeparatingLeft := fun t ↦ hsep _ (hclamp_mem t)
  have hcont' : ∀ x y : E, Continuous (fun t ↦ B' t x y) := fun x y ↦
    (hcont x y).comp_continuous hclamp_cont hclamp_mem
  let p0 : ℕ := sigPos (B' 0).toQuadraticMap
  let U : Set ℝ := {t | sigPos (B' t).toQuadraticMap = p0}
  let V : Set ℝ := {t | sigPos (B' t).toQuadraticMap ≠ p0}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨δ, hδ, hloc⟩ :=
      exists_pos_forall_sigPos_eq hsymm' (fun x y ↦ (hcont' x y).continuousAt) (hsep' t₀)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
    exact (hloc t hdist).2.trans ht₀
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨δ, hδ, hloc⟩ :=
      exists_pos_forall_sigPos_eq hsymm' (fun x y ↦ (hcont' x y).continuousAt) (hsep' t₀)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
    intro heq
    exact ht₀ ((hloc t hdist).2.symm.trans heq)
  have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U ∪ V := fun t _ ↦ by
    by_cases h : sigPos (B' t).toQuadraticMap = p0
    · exact Or.inl h
    · exact Or.inr h
  have h0U : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ U := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  have hdisj : ¬(Set.Icc (0 : ℝ) 1 ∩ V).Nonempty := by
    intro hVne
    obtain ⟨t, _, htU, htV⟩ := hconn U V hU_open hV_open hcov ⟨0, h0U⟩ hVne
    exact htV htU
  have h1U : (1 : ℝ) ∈ U := by
    by_contra h1not
    exact hdisj ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h1not⟩⟩
  have hB1 : B' 1 = B 1 := by simp [B', hclamp_eq 1 ⟨zero_le_one, le_rfl⟩]
  have hB0 : B' 0 = B 0 := by simp [B', hclamp_eq 0 ⟨le_rfl, zero_le_one⟩]
  change sigPos (B' 1).toQuadraticMap = sigPos (B' 0).toQuadraticMap at h1U
  rwa [hB1, hB0] at h1U

end SignatureContinuity

/-! ### 3. Graded Bilinear Spaces, Hard Lefschetz, and Hodge--Riemann -/

section GradedLefschetz

/-- A finite-dimensional `ℤ`-graded real vector space with parity `parity` and a symmetric
nondegenerate degree-0 bilinear form `form`. -/
structure GradedBilin (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] where
  /-- Homogeneous components `gr k ⊆ E` for `k : ℤ`. -/
  gr : ℤ → Submodule ℝ E
  /-- `E` is the internal direct sum of the homogeneous components `gr k`. -/
  isInternal : DirectSum.IsInternal gr
  /-- Parity degree `d ∈ ℤ` (for `B_w`, `d = ℓ(w)`). -/
  parity : ℤ
  /-- Components of opposite parity vanish. -/
  gr_eq_bot_of_odd : ∀ k : ℤ, ¬(2 ∣ parity - k) → gr k = ⊥
  /-- Degree-0 symmetric nondegenerate bilinear form on `E`. -/
  form : LinearMap.BilinForm ℝ E
  /-- Symmetry of `form`. -/
  form_symm : LinearMap.BilinForm.IsSymm form
  /-- Nondegeneracy of `form`. -/
  form_sep : form.SeparatingLeft
  /-- Degree-0 orthogonality: `gr k` is orthogonal to `gr m` whenever `k + m ≠ 0`. -/
  form_graded : ∀ k m : ℤ, k + m ≠ 0 → ∀ x ∈ gr k, ∀ y ∈ gr m, form x y = 0

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Canonical linear equivalence `E ≃ₗ[ℝ] ⨁ k : ℤ, G.gr k` from `G.isInternal`. -/
noncomputable def GradedBilin.toDirectSum (G : GradedBilin E) :
    E ≃ₗ[ℝ] DirectSum ℤ (fun k ↦ G.gr k) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.gr) G.isInternal).symm

/-- Every vector in `E` is a finite sum of its homogeneous components. -/
theorem GradedBilin.sum_comp_eq (G : GradedBilin E) (x : E) :
    ∃ s : Finset ℤ, ∑ k ∈ s, (G.toDirectSum x k).1 = x := by
  classical
  refine ⟨(G.toDirectSum x).support, ?_⟩
  have h1 : ∑ k ∈ (G.toDirectSum x).support,
      DirectSum.of (fun m ↦ G.gr m) k (G.toDirectSum x k) = G.toDirectSum x :=
    DirectSum.sum_support_of (G.toDirectSum x)
  have h2 := congrArg (DirectSum.coeLinearMap G.gr) h1
  rw [map_sum] at h2
  have h3 : DirectSum.coeLinearMap G.gr (G.toDirectSum x) = x :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap G.gr) G.isInternal).apply_symm_apply x
  rw [h3] at h2
  simpa [DirectSum.coeLinearMap_of] using h2

/-- Predicate that `L : Module.End ℝ E` is a degree-`+2` `G.form`-self-adjoint operator. -/
structure IsLefschetzOp (G : GradedBilin E) (L : Module.End ℝ E) : Prop where
  /-- `L` raises degree by `+2`. -/
  map_gr : ∀ (k : ℤ) (x : E), x ∈ G.gr k → L x ∈ G.gr (k + 2)
  /-- `L` is self-adjoint with respect to `G.form`. -/
  selfAdj : ∀ x y : E, G.form (L x) y = G.form x (L y)

theorem IsLefschetzOp.pow_map_gr {G : GradedBilin E} {L : Module.End ℝ E} (hL : IsLefschetzOp G L)
    (m : ℕ) (k : ℤ) {x : E} (hx : x ∈ G.gr k) : (L ^ m) x ∈ G.gr (k + 2 * m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have hstep := hL.map_gr (k + 2 * m) _ ih
    have hdeg : k + 2 * (m : ℤ) + 2 = k + 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [hdeg] at hstep

theorem IsLefschetzOp.pow_selfAdj {G : GradedBilin E} {L : Module.End ℝ E} (hL : IsLefschetzOp G L)
    (m : ℕ) (x y : E) : G.form ((L ^ m) x) y = G.form x ((L ^ m) y) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp, hL.selfAdj, ih, ← mul_apply_eq_comp, ← pow_succ]

theorem IsLefschetzOp.add {G : GradedBilin E} {L₁ L₂ : Module.End ℝ E}
    (h₁ : IsLefschetzOp G L₁) (h₂ : IsLefschetzOp G L₂) : IsLefschetzOp G (L₁ + L₂) where
  map_gr k x hx := Submodule.add_mem _ (h₁.map_gr k x hx) (h₂.map_gr k x hx)
  selfAdj x y := by
    simp only [LinearMap.add_apply, map_add]
    rw [h₁.selfAdj, h₂.selfAdj]

theorem IsLefschetzOp.smul {G : GradedBilin E} {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (c : ℝ) : IsLefschetzOp G (c • L) where
  map_gr k x hx := Submodule.smul_mem _ c (hL.map_gr k x hx)
  selfAdj x y := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [hL.selfAdj]

/-- The degree-0 pairing between `G.gr k` and `G.gr (-k)` is left-separating. -/
theorem form_sep_gr (G : GradedBilin E) (k : ℤ) {x : E} (hx : x ∈ G.gr k)
    (hzero : ∀ y ∈ G.gr (-k), G.form x y = 0) : x = 0 := by
  refine G.form_sep x fun y ↦ ?_
  obtain ⟨s, hs⟩ := G.sum_comp_eq y
  rw [← hs, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : m = -k
  · subst hm
    exact hzero _ (G.toDirectSum y (-k)).2
  · exact G.form_graded k m (by omega) x hx _ (G.toDirectSum y m).2

/-- Duality of homogeneous dimensions: `finrank (G.gr (-k)) = finrank (G.gr k)`. -/
theorem finrank_gr_neg_eq (G : GradedBilin E) (k : ℤ) :
    Module.finrank ℝ (G.gr (-k)) = Module.finrank ℝ (G.gr k) := by
  have hle : ∀ m : ℤ, Module.finrank ℝ (G.gr m) ≤ Module.finrank ℝ (G.gr (-m)) := fun m ↦ by
    let φ : G.gr m →ₗ[ℝ] Module.Dual ℝ (G.gr (-m)) :=
      { toFun := fun x ↦
          { toFun := fun y ↦ G.form x.1 y.1
            map_add' := fun a b ↦ by simp
            map_smul' := fun c a ↦ by simp }
        map_add' := fun a b ↦ by ext y; simp
        map_smul' := fun c a ↦ by ext y; simp }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      exact form_sep_gr G m x.2 fun y hy ↦ congrArg (fun f ↦ f ⟨y, hy⟩) hx
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Subspace.dual_finrank_eq] using h1
  have h1 := hle (-k)
  rw [neg_neg] at h1
  exact le_antisymm h1 (hle k)

/-- The finite support `{k : ℤ | G.gr k ≠ ⊥}` is bounded: `G.gr k = ⊥` for large `|k|`. -/
theorem exists_gr_eq_bot_of_gt (G : GradedBilin E) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → G.gr k = ⊥ := by
  classical
  have hfin : {k : ℤ | G.gr k ≠ ⊥}.Finite := by
    by_contra hinf
    obtain ⟨s, hssub, hscard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℝ E + 1)
    have hpick : ∀ k : s, ∃ v : E, v ∈ G.gr k.1 ∧ v ≠ 0 := fun k ↦ by
      by_contra h
      push Not at h
      exact hssub k.2 (eq_bot_iff.mpr fun x hx ↦ by simp [h x hx])
    choose v hvmem hvne using hpick
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hcomp := congrArg
        (fun x ↦ ((DirectSum.component ℝ ℤ (fun i ↦ G.gr i) k.1) (G.toDirectSum x)).1) hc
      rw [map_sum, map_sum, map_zero, map_zero, Submodule.coe_sum] at hcomp
      have hterm : ∀ i : s,
          (G.toDirectSum (c i • v i) k.1).1 = if i = k then c k • v k else 0 := by
        intro i
        have hmem : c i • v i ∈ G.gr i.1 := Submodule.smul_mem _ _ (hvmem i)
        by_cases hik : i = k
        · subst hik
          rw [ite_eq_left rfl]
          have h := G.isInternal.ofBijective_coeLinearMap_of_mem hmem
          exact congrArg Subtype.val h
        · rw [ite_eq_right hik]
          have hne' : i.1 ≠ k.1 := fun h ↦ hik (Subtype.ext h)
          have h := G.isInternal.ofBijective_coeLinearMap_of_mem_ne hne' hmem
          exact congrArg Subtype.val h
      change ∑ i : s, (G.toDirectSum (c i • v i) k.1).1 = 0 at hcomp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcomp
      exact (smul_eq_zero.mp hcomp).resolve_right (hvne k)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hscard] at hle
    omega
  let S : Finset ℤ := hfin.toFinset
  let N : ℕ := S.sup Int.natAbs
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hne
  have hkS : k ∈ S := hfin.mem_toFinset.mpr hne
  have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hkS
  have hlt : (N : ℤ) < (k.natAbs : ℤ) := by
    simpa [Int.natCast_natAbs] using hk
  omega

/-- The Lefschetz bilinear form `F_k(x, y) = G.form (L^k x) y` on `G.gr (-k)`. -/
def lefForm (G : GradedBilin E) (L : Module.End ℝ E) (k : ℕ) :
    LinearMap.BilinForm ℝ (G.gr (-(k : ℤ))) where
  toFun x :=
    { toFun := fun y ↦ G.form ((L ^ k) x.1) y.1
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  map_add' a b := by ext y; simp
  map_smul' c a := by ext y; simp

@[simp]
theorem lefForm_apply (G : GradedBilin E) (L : Module.End ℝ E) (k : ℕ)
    (x y : G.gr (-(k : ℤ))) :
    lefForm G L k x y = G.form ((L ^ k) x.1) y.1 := rfl

theorem lefForm_isSymm (G : GradedBilin E) {L : Module.End ℝ E} (hL : IsLefschetzOp G L) (k : ℕ) :
    LinearMap.BilinForm.IsSymm (lefForm G L k) :=
  ⟨fun x y ↦ by
    simp only [lefForm_apply]
    rw [hL.pow_selfAdj, G.form_symm.eq]⟩

/-- **Hard Lefschetz**: `lefForm G L k` is nondegenerate on `G.gr (-k)` for every `k : ℕ`. -/
def IsHardLefschetz (G : GradedBilin E) (L : Module.End ℝ E) : Prop :=
  ∀ k : ℕ, (lefForm G L k).SeparatingLeft

/-- Hard Lefschetz is equivalent to injectivity of `L^k` on `G.gr (-k)` for every `k : ℕ`. -/
theorem isHardLefschetz_iff_inj (G : GradedBilin E) {L : Module.End ℝ E} (hL : IsLefschetzOp G L) :
    IsHardLefschetz G L ↔ ∀ (k : ℕ) (x : E), x ∈ G.gr (-(k : ℤ)) → (L ^ k) x = 0 → x = 0 := by
  constructor
  · intro hHL k x hx h0
    have hsub : (⟨x, hx⟩ : G.gr (-(k : ℤ))) = 0 :=
      hHL k ⟨x, hx⟩ fun y ↦ by simp [lefForm_apply, h0]
    exact congrArg Subtype.val hsub
  · intro hinj k x hx
    apply Subtype.ext
    refine hinj k x.1 x.2 ?_
    have hmem : (L ^ k) x.1 ∈ G.gr (k : ℤ) := by
      have h := hL.pow_map_gr k (-(k : ℤ)) x.2
      have hdeg : -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) := by ring
      rwa [hdeg] at h
    exact form_sep_gr G (k : ℤ) hmem fun y hy ↦ hx ⟨y, hy⟩

/-- Hard Lefschetz implies injectivity of `L : G.gr (-(k + 2)) → G.gr (-k)` for every `k : ℕ`. -/
theorem IsHardLefschetz.inj_step {G : GradedBilin E} {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) (k : ℕ)
    {x : E} (hx : x ∈ G.gr (-((k + 2 : ℕ) : ℤ))) (hLx : L x = 0) : x = 0 := by
  refine (isHardLefschetz_iff_inj G hL).mp hHL (k + 2) x hx ?_
  rw [pow_succ, mul_apply_eq_comp, hLx, map_zero]

/-- Primitive subspace `primSub G L k = {x ∈ G.gr (-k) | L^(k+1) x = 0}`. -/
def primSub (G : GradedBilin E) (L : Module.End ℝ E) (k : ℕ) :
    Submodule ℝ (G.gr (-(k : ℤ))) where
  carrier := {x | (L ^ (k + 1)) x.1 = 0}
  add_mem' := fun {a b} ha hb ↦ by
    change (L ^ (k + 1)) (a.1 + b.1) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by change (L ^ (k + 1)) 0 = 0; simp
  smul_mem' := fun c {a} ha ↦ by
    change (L ^ (k + 1)) (c • a.1) = 0
    rw [map_smul, ha, smul_zero]

@[simp]
theorem mem_primSub_iff (G : GradedBilin E) (L : Module.End ℝ E) (k : ℕ)
    (x : G.gr (-(k : ℤ))) :
    x ∈ primSub G L k ↔ (L ^ (k + 1)) x.1 = 0 := Iff.rfl

/-- The Hodge--Riemann sign `(-1)^((d - k) / 2)`. -/
noncomputable def hrSign (d : ℤ) (k : ℕ) : ℝ := (-1 : ℝ) ^ ((d - (k : ℤ)) / 2)

theorem hrSign_add_two (d : ℤ) (k : ℕ) : hrSign d (k + 2) = -hrSign d k := by
  unfold hrSign
  have hdiv : (d - ((k + 2 : ℕ) : ℤ)) / 2 = (d - (k : ℤ)) / 2 + (-1) := by push_cast; omega
  rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

theorem hrSign_parity_add_two (d : ℤ) (k : ℕ) : hrSign (d + 2) k = -hrSign d k := by
  unfold hrSign
  have hdiv : (d + 2 - (k : ℤ)) / 2 = (d - (k : ℤ)) / 2 + 1 := by omega
  rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

theorem hrSign_add_one_succ (d : ℤ) (k : ℕ) : hrSign (d + 1) (k + 1) = hrSign d k := by
  unfold hrSign
  have h : d + 1 - ((k + 1 : ℕ) : ℤ) = d - (k : ℤ) := by push_cast; ring
  rw [h]

theorem hrSign_add_one_zero (d : ℤ) : hrSign (d + 1) 0 = -hrSign d 1 := by
  unfold hrSign
  simp only [Nat.cast_zero, Nat.cast_one]
  have hdiv : (d + 1 - 0) / 2 = (d - 1) / 2 + 1 := by omega
  rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

theorem hrSign_eq_one_or_neg_one (d : ℤ) (k : ℕ) : hrSign d k = 1 ∨ hrSign d k = -1 := by
  unfold hrSign
  rcases Int.even_or_odd ((d - (k : ℤ)) / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; rw [hm, ← two_mul, zpow_mul]; norm_num
  · right; rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num

theorem hrSign_eq_one_iff (d : ℤ) (k : ℕ) : hrSign d k = 1 ↔ Even ((d - (k : ℤ)) / 2) := by
  unfold hrSign
  constructor
  · intro h
    rcases Int.even_or_odd ((d - (k : ℤ)) / 2) with hev | ⟨m, hm⟩
    · exact hev
    · exfalso; rw [hm, zpow_add₀ (by norm_num), zpow_mul] at h; norm_num at h
  · rintro ⟨m, hm⟩; rw [hm, ← two_mul, zpow_mul]; norm_num

/-- **Hodge--Riemann Bilinear Relations**: Hard Lefschetz holds and on each primitive subspace
`primSub G L k`, `hrSign G.parity k * lefForm G L k` is positive definite. -/
def IsHodgeRiemann (G : GradedBilin E) (L : Module.End ℝ E) : Prop :=
  IsHardLefschetz G L ∧
    ∀ (k : ℕ) (x : G.gr (-(k : ℤ))), x ∈ primSub G L k → x ≠ 0 →
      0 < hrSign G.parity k * lefForm G L k x x

/-! ### 4. Lefschetz Decomposition, Signature Characterization, and Continuity -/

/-- The step map `L : G.gr (-(k + 2)) →ₗ[ℝ] G.gr (-k)`. -/
def lefStepMap (G : GradedBilin E) {L : Module.End ℝ E} (hL : IsLefschetzOp G L) (k : ℕ) :
    G.gr (-((k + 2 : ℕ) : ℤ)) →ₗ[ℝ] G.gr (-(k : ℤ)) where
  toFun x := ⟨L x.1, by
    have h := hL.map_gr (-((k + 2 : ℕ) : ℤ)) x.1 x.2
    have hdeg : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by push_cast; ring
    rwa [hdeg] at h⟩
  map_add' a b := Subtype.ext (map_add L a.1 b.1)
  map_smul' c a := Subtype.ext (map_smul L c a.1)

theorem lefStepMap_injective (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) (k : ℕ) :
    Function.Injective (lefStepMap G hL k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  exact hHL.inj_step hL k x.2 (congrArg Subtype.val hx)

/-- **One-step Lefschetz Decomposition**: under Hard Lefschetz, `G.gr (-k)` is the
`lefForm G L k`-orthogonal direct sum of `primSub G L k` and `LinearMap.range (lefStepMap G hL k)`.
-/
theorem lefschetz_decomp_step (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) (k : ℕ) :
    IsCompl (primSub G L k) (LinearMap.range (lefStepMap G hL k)) ∧
      ∀ x ∈ primSub G L k, ∀ y ∈ LinearMap.range (lefStepMap G hL k),
        lefForm G L k x y = 0 := by
  have hortho : ∀ x ∈ primSub G L k, ∀ y ∈ LinearMap.range (lefStepMap G hL k),
      lefForm G L k x y = 0 := by
    intro x hx y hy
    obtain ⟨z, rfl⟩ := hy
    simp only [lefForm_apply, lefStepMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hL.selfAdj, ← mul_apply_eq_comp, ← pow_succ', hx, map_zero, LinearMap.zero_apply]
  have hdisj : Disjoint (primSub G L k) (LinearMap.range (lefStepMap G hL k)) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨z, rfl⟩ := hy
    have h0 : (L ^ (k + 2)) z.1 = 0 := by
      rw [pow_succ, mul_apply_eq_comp]
      exact hx
    have hz : z.1 = 0 := (isHardLefschetz_iff_inj G hL).mp hHL (k + 2) z.1 z.2 h0
    apply Subtype.ext
    simp [lefStepMap, hz]
  have hdim_range : Module.finrank ℝ (LinearMap.range (lefStepMap G hL k)) =
      Module.finrank ℝ (G.gr (-((k + 2 : ℕ) : ℤ))) :=
    LinearMap.finrank_range_of_inj (lefStepMap_injective G hL hHL k)
  have hdim_prim : Module.finrank ℝ (G.gr (-(k : ℤ))) ≤
      Module.finrank ℝ (primSub G L k) + Module.finrank ℝ (G.gr (-((k + 2 : ℕ) : ℤ))) := by
    let ψ : G.gr (-(k : ℤ)) →ₗ[ℝ] G.gr ((k + 2 : ℕ) : ℤ) :=
      { toFun := fun x ↦ ⟨(L ^ (k + 1)) x.1, by
          have h := hL.pow_map_gr (k + 1) (-(k : ℤ)) x.2
          have hdeg : -(k : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
          rwa [hdeg] at h⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1)
        map_smul' := fun c a ↦ Subtype.ext (map_smul _ c a.1) }
    have hker : LinearMap.ker ψ = primSub G L k := by
      ext x
      simp [ψ, primSub, Subtype.ext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hle : Module.finrank ℝ (LinearMap.range ψ) ≤
        Module.finrank ℝ (G.gr ((k + 2 : ℕ) : ℤ)) := Submodule.finrank_le _
    rw [hker] at hrn
    rw [← finrank_gr_neg_eq G ((k + 2 : ℕ) : ℤ)] at hle
    omega
  have hcodisj : Codisjoint (primSub G L k) (LinearMap.range (lefStepMap G hL k)) := by
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (primSub G L k) (LinearMap.range (lefStepMap G hL k))
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_range] at hsup
    omega
  exact ⟨⟨hdisj, hcodisj⟩, hortho⟩

theorem finrank_primSub (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) (k : ℕ) :
    Module.finrank ℝ (primSub G L k) + Module.finrank ℝ (G.gr (-((k + 2 : ℕ) : ℤ))) =
      Module.finrank ℝ (G.gr (-(k : ℤ))) := by
  have h := Submodule.finrank_add_eq_of_isCompl (lefschetz_decomp_step G hL hHL k).1
  rwa [LinearMap.finrank_range_of_inj (lefStepMap_injective G hL hHL k)] at h

theorem sigPos_lefForm_step (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) (k : ℕ) :
    sigPos (lefForm G L k).toQuadraticMap =
      sigPos ((lefForm G L k).toQuadraticMap.restrict (primSub G L k)) +
        sigPos (lefForm G L (k + 2)).toQuadraticMap := by
  obtain ⟨hcompl, hortho⟩ := lefschetz_decomp_step G hL hHL k
  have hadd := (sigPos_add_of_isCompl_ortho (lefForm_isSymm G hL k) hcompl hortho).1
  rw [← hadd]
  congr 1
  let e : G.gr (-((k + 2 : ℕ) : ℤ)) ≃ₗ[ℝ] LinearMap.range (lefStepMap G hL k) :=
    LinearEquiv.ofInjective (lefStepMap G hL k) (lefStepMap_injective G hL hHL k)
  symm
  refine sigPos_of_equiv e fun x ↦ ?_
  change G.form ((L ^ k) (L x.1)) (L x.1) = G.form ((L ^ (k + 2)) x.1) x.1
  rw [← hL.selfAdj, ← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ]

/-- Intrinsic expected primitive dimension `dim G.gr (-k) - dim G.gr (-(k + 2))`. -/
noncomputable def primDim (G : GradedBilin E) (k : ℕ) : ℕ :=
  Module.finrank ℝ (G.gr (-(k : ℤ))) - Module.finrank ℝ (G.gr (-((k + 2 : ℕ) : ℤ)))

theorem primDim_def (G : GradedBilin E) (k : ℕ) :
    primDim G k =
      Module.finrank ℝ (G.gr (-(k : ℤ))) - Module.finrank ℝ (G.gr (-((k + 2 : ℕ) : ℤ))) := rfl

/-- Intrinsic expected `sigPos` of `lefForm G L k` when `IsHodgeRiemann G L` holds, defined using
a uniform upper bound `M` on the graded support. -/
noncomputable def hrSigPosBound (G : GradedBilin E) (M k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M,
    if hrSign G.parity (k + 2 * j) = 1 then primDim G (k + 2 * j) else 0

theorem hrSigPosBound_zero (G : GradedBilin E) (k : ℕ) : hrSigPosBound G 0 k = 0 := by
  unfold hrSigPosBound; simp

theorem hrSigPosBound_eq_zero_of_gt (G : GradedBilin E) {N M k : ℕ}
    (hN : ∀ m : ℤ, (N : ℤ) < |m| → G.gr m = ⊥) (hk : N < k) :
    hrSigPosBound G M k = 0 := by
  unfold hrSigPosBound
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs
  · unfold primDim
    have hb : G.gr (-((k + 2 * j : ℕ) : ℤ)) = ⊥ :=
      hN _ (by rw [abs_neg, Int.abs_natCast]; omega)
    rw [hb, finrank_bot, Nat.zero_sub]
  · rfl

theorem hrSigPosBound_step (G : GradedBilin E) (M k : ℕ) :
    hrSigPosBound G (M + 1) k =
      (if hrSign G.parity k = 1 then primDim G k else 0) + hrSigPosBound G M (k + 2) := by
  unfold hrSigPosBound
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdeg : k + 2 * (j + 1) = k + 2 + 2 * j := by omega
  rw [hdeg]

theorem hrSigPosBound_eq_of_ge (G : GradedBilin E) {N M₁ M₂ k : ℕ}
    (hN : ∀ m : ℤ, (N : ℤ) < |m| → G.gr m = ⊥) (h₁ : N < k + 2 * M₁) (h₂ : N < k + 2 * M₂) :
    hrSigPosBound G M₁ k = hrSigPosBound G M₂ k := by
  have hzero : ∀ j : ℕ, N < k + 2 * j → primDim G (k + 2 * j) = 0 := fun j hj ↦ by
    unfold primDim
    have hbot : G.gr (-((k + 2 * j : ℕ) : ℤ)) = ⊥ :=
      hN _ (by rw [abs_neg, Int.abs_natCast]; omega)
    rw [hbot, finrank_bot, Nat.zero_sub]
  have haux : ∀ a b : ℕ, a ≤ b → N < k + 2 * a →
      hrSigPosBound G a k = hrSigPosBound G b k := by
    intro a b hab ha
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [← add_assoc, ih (Nat.le_add_right a c)]
      conv_rhs => unfold hrSigPosBound; rw [Finset.sum_range_succ]
      rw [hzero (a + c) (by omega)]
      simp [hrSigPosBound]
  rcases le_total M₁ M₂ with hle | hle
  · exact haux M₁ M₂ hle h₁
  · exact (haux M₂ M₁ hle h₂).symm

/-- **Signature Characterization of Hodge--Riemann**: given a bound `N` on the graded support of `G`
and Hard Lefschetz for `L`, `IsHodgeRiemann G L` holds if and only if for every `k : ℕ`,
`sigPos (lefForm G L k) = hrSigPosBound G (N + 1) k`. -/
theorem isHodgeRiemann_iff_sigPos (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHL : IsHardLefschetz G L) {N : ℕ}
    (hN : ∀ m : ℤ, (N : ℤ) < |m| → G.gr m = ⊥) :
    IsHodgeRiemann G L ↔
      ∀ k : ℕ, sigPos (lefForm G L k).toQuadraticMap = hrSigPosBound G (N + 1) k := by
  have hbot_large : ∀ k : ℕ, N < k → G.gr (-(k : ℤ)) = ⊥ := fun k hk ↦
    hN _ (by rw [abs_neg, Int.abs_natCast]; omega)
  have hprim_eq : ∀ k : ℕ, Module.finrank ℝ (primSub G L k) = primDim G k := fun k ↦ by
    have h := finrank_primSub G hL hHL k
    unfold primDim; omega
  have hpos_prim : ∀ k : ℕ,
      (∀ x : G.gr (-(k : ℤ)), x ∈ primSub G L k → x ≠ 0 →
        0 < hrSign G.parity k * lefForm G L k x x) ↔
      sigPos ((lefForm G L k).toQuadraticMap.restrict (primSub G L k)) =
        if hrSign G.parity k = 1 then primDim G k else 0 := by
    intro k
    have hsymm := lefForm_isSymm G hL k
    have hsep_prim :
        (LinearMap.BilinForm.restrict (lefForm G L k) (primSub G L k)).SeparatingLeft := by
      intro x hx
      have h0 : x.1 = 0 := by
        obtain ⟨hcompl, hortho⟩ := lefschetz_decomp_step G hL hHL k
        refine hHL k x.1 fun y ↦ ?_
        have hy : y ∈ primSub G L k ⊔ LinearMap.range (lefStepMap G hL k) := by
          rw [hcompl.sup_eq_top]; trivial
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
        rw [map_add, hortho x.1 x.2 v hv, add_zero]
        exact hx ⟨u, hu⟩
      exact Subtype.ext h0
    have hsum_prim := sigPos_add_sigNeg_of_separatingLeft
      (LinearMap.BilinForm.restrict (lefForm G L k) (primSub G L k))
      (hsymm.restrict (primSub G L k)) hsep_prim
    have hres : (LinearMap.BilinForm.restrict (lefForm G L k) (primSub G L k)).toQuadraticMap =
        (lefForm G L k).toQuadraticMap.restrict (primSub G L k) := by
      ext x; rfl
    rw [hres] at hsum_prim
    rcases hrSign_eq_one_or_neg_one G.parity k with h1 | hm1
    · rw [h1, ite_eq_left rfl, ← hprim_eq k]
      simp only [one_mul]
      rw [← posDef_iff_sigPos_eq_finrank]
      constructor
      · intro h ⟨x, hx⟩ hne
        exact h x hx (fun h0 ↦ hne (Subtype.ext h0))
      · intro h x hx hne
        exact h ⟨x, hx⟩ (fun h0 ↦ hne (congrArg Subtype.val h0))
    · rw [hm1, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
      have hiff : sigPos ((lefForm G L k).toQuadraticMap.restrict (primSub G L k)) = 0 ↔
          sigNeg ((lefForm G L k).toQuadraticMap.restrict (primSub G L k)) =
            Module.finrank ℝ (primSub G L k) := by
        omega
      rw [hiff, ← negDef_iff_sigNeg_eq_finrank]
      constructor
      · intro h ⟨x, hx⟩ hne
        have := h x hx (fun h0 ↦ hne (Subtype.ext h0))
        simpa [QuadraticMap.restrict_apply] using this
      · intro h x hx hne
        have := h ⟨x, hx⟩ (fun h0 ↦ hne (congrArg Subtype.val h0))
        simpa [QuadraticMap.restrict_apply] using this
  constructor
  · intro hHR
    have hrec : ∀ m : ℕ, ∀ k : ℕ, N < k + 2 * m →
        sigPos (lefForm G L k).toQuadraticMap = hrSigPosBound G m k := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have hbot : G.gr (-(k : ℤ)) = ⊥ := hbot_large k (by omega)
        have hfin : Module.finrank ℝ (G.gr (-(k : ℤ))) = 0 := by rw [hbot, finrank_bot]
        have hle := sigPos_le_finrank (lefForm G L k).toQuadraticMap
        rw [hfin] at hle
        simp [hrSigPosBound, Nat.eq_zero_of_le_zero hle]
      | succ m ih =>
        intro k hk
        rw [sigPos_lefForm_step G hL hHL k, (hpos_prim k).mp (hHR.2 k),
          ih (k + 2) (by omega), hrSigPosBound_step G m k]
    intro k
    exact hrec (N + 1) k (by omega)
  · intro hsig
    refine ⟨hHL, fun k ↦ (hpos_prim k).mpr ?_⟩
    have hstep := sigPos_lefForm_step G hL hHL k
    rw [hsig k, hsig (k + 2)] at hstep
    have heq1 : hrSigPosBound G (N + 1) k = hrSigPosBound G (N + 2) k :=
      hrSigPosBound_eq_of_ge G hN (by omega) (by omega)
    rw [heq1, hrSigPosBound_step G (N + 1) k] at hstep
    omega

/-- **Hodge--Riemann Continuity Theorem**: along a continuous path `L : [0, 1] → End ℝ E` of
Lefschetz operators satisfying Hard Lefschetz at every `t ∈ [0, 1]`, `IsHodgeRiemann G (L 0)`
implies `IsHodgeRiemann G (L 1)`. -/
theorem isHodgeRiemann_of_continuousOn_Icc (G : GradedBilin E) {L : ℝ → Module.End ℝ E}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLefschetzOp G (L t))
    (hcont : ∀ x y : E, ContinuousOn (fun t ↦ G.form (L t x) y) (Set.Icc (0 : ℝ) 1))
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsHardLefschetz G (L t))
    (hHR0 : IsHodgeRiemann G (L 0)) :
    IsHodgeRiemann G (L 1) := by
  obtain ⟨N, hN⟩ := exists_gr_eq_bot_of_gt G
  have hcont_pow : ∀ (k : ℕ) (x y : E),
      ContinuousOn (fun t ↦ G.form (((L t) ^ k) x) y) (Set.Icc (0 : ℝ) 1) := by
    let b := Module.finBasis ℝ E
    have hdual : ∀ i : Fin (Module.finrank ℝ E), ∃ yi : E, ∀ z : E, b.repr z i = G.form z yi := by
      let φ : E →ₗ[ℝ] Module.Dual ℝ E := G.form
      have hinj : Function.Injective φ :=
        LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp G.form_sep)
      have hsurj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).mp hinj
      intro i
      obtain ⟨yi, hyi⟩ := hsurj (b.coord i)
      refine ⟨yi, fun z ↦ ?_⟩
      have h1 := congrArg (fun f : Module.Dual ℝ E ↦ f z) hyi.symm
      rw [G.form_symm.eq]
      simpa [φ] using h1
    choose dualVec hdualVec using hdual
    intro k
    induction k with
    | zero =>
      intro x y
      simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ G.form x y) (Set.Icc 0 1))
    | succ k ih =>
      intro x y
      have hexp : ∀ t, G.form (((L t) ^ (k + 1)) x) y =
          ∑ i : Fin (Module.finrank ℝ E),
            G.form (L t x) (dualVec i) * G.form (((L t) ^ k) (b i)) y := by
        intro t
        rw [pow_succ, mul_apply_eq_comp]
        have hsum : L t x = ∑ i, b.repr (L t x) i • b i := (b.sum_repr (L t x)).symm
        conv_lhs => rw [hsum]
        rw [map_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, hdualVec i]
      simp_rw [hexp]
      exact continuousOn_sum_finset Finset.univ _ fun i _ ↦
        (hcont x (dualVec i)).mul (ih (b i) y)
  rw [isHodgeRiemann_iff_sigPos G (hL 1 ⟨zero_le_one, le_rfl⟩) (hHL 1 ⟨zero_le_one, le_rfl⟩) hN]
  have hsig0 := (isHodgeRiemann_iff_sigPos G (hL 0 ⟨le_rfl, zero_le_one⟩)
    (hHL 0 ⟨le_rfl, zero_le_one⟩) hN).mp hHR0
  intro k
  rw [← hsig0 k]
  exact sigPos_eq_of_continuousOn_Icc
    (B := fun t ↦ lefForm G (L t) k)
    (fun t ht ↦ lefForm_isSymm G (hL t ht) k)
    (fun x y ↦ hcont_pow k x.1 y.1)
    (fun t ht ↦ hHL t ht k)

/-- Restrict a `GradedBilin` to a graded, `G.form`-nondegenerate submodule `U ≤ E`. -/
def GradedBilin.restrict (G : GradedBilin E) (U : Submodule ℝ E)
    (hUgr : ∀ x ∈ U, ∀ k : ℤ, (G.toDirectSum x k).1 ∈ U)
    (hUsep : (LinearMap.BilinForm.restrict G.form U).SeparatingLeft) :
    GradedBilin U where
  gr k := (G.gr k).comap U.subtype
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      rintro ⟨x, hxU⟩ hxi hxrest
      apply Subtype.ext
      have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top G.gr).mp
        G.isInternal).1
      have hdisj := iSupIndep_def.mp hind i
      rw [Submodule.disjoint_def] at hdisj
      refine hdisj x hxi ?_
      have hmap : U.subtype ⟨x, hxU⟩ ∈
          Submodule.map U.subtype (⨆ j ≠ i, (G.gr j).comap U.subtype) :=
        Submodule.mem_map_of_mem hxrest
      simp only [Submodule.map_iSup] at hmap
      have hle : (⨆ j, ⨆ (_ : j ≠ i), Submodule.map U.subtype ((G.gr j).comap U.subtype)) ≤
          ⨆ j, ⨆ (_ : j ≠ i), G.gr j :=
        iSup_le fun j ↦ iSup_le fun hji ↦
          le_iSup_of_le j (le_iSup_of_le hji (Submodule.map_comap_le _ _))
      exact hle hmap
    · rw [eq_top_iff]
      rintro ⟨x, hxU⟩ _
      obtain ⟨s, hs⟩ := G.sum_comp_eq x
      have hmem : (⟨x, hxU⟩ : U) =
          ∑ k ∈ s, (⟨(G.toDirectSum x k).1, hUgr x hxU k⟩ : U) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hs.symm
      rw [hmem]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      exact Submodule.mem_iSup_of_mem k (G.toDirectSum x k).2
  parity := G.parity
  gr_eq_bot_of_odd k hk := by
    rw [G.gr_eq_bot_of_odd k hk]
    ext ⟨x, _⟩
    simp
  form := LinearMap.BilinForm.restrict G.form U
  form_symm := G.form_symm.restrict U
  form_sep := hUsep
  form_graded k m hkm x hx y hy := G.form_graded k m hkm x.1 hx y.1 hy

/-- Orthogonal direct summands of a Hodge--Riemann space inherit `IsHodgeRiemann`. -/
theorem isHodgeRiemann_restrict_of_isCompl_ortho (G : GradedBilin E) {L : Module.End ℝ E}
    (hL : IsLefschetzOp G L) (hHR : IsHodgeRiemann G L)
    {U V : Submodule ℝ E} (hcompl : IsCompl U V)
    (hortho : ∀ u ∈ U, ∀ v ∈ V, G.form u v = 0)
    (hUgr : ∀ x ∈ U, ∀ k : ℤ, (G.toDirectSum x k).1 ∈ U)
    (hUL : ∀ u ∈ U, L u ∈ U) :
    ∃ (hUsep : (LinearMap.BilinForm.restrict G.form U).SeparatingLeft),
      IsHodgeRiemann (G.restrict U hUgr hUsep) (L.restrict hUL) := by
  have hUsep : (LinearMap.BilinForm.restrict G.form U).SeparatingLeft := by
    intro u hu
    apply Subtype.ext
    refine G.form_sep u.1 fun y ↦ ?_
    have hy : y ∈ U ⊔ V := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, hortho u.1 u.2 v' hv', add_zero]
    exact hu ⟨u', hu'⟩
  have hpow : ∀ m (a : U), (((L.restrict hUL) ^ m) a).1 = (L ^ m) a.1 := fun m a ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      exact congrArg L ih
  refine ⟨hUsep, ?_, ?_⟩
  · intro k x hx
    apply Subtype.ext
    apply Subtype.ext
    have hx' : (L ^ k) x.1.1 = 0 := by
      refine form_sep_gr G (k : ℤ) ?_ fun y hy ↦ ?_
      · have h := hL.pow_map_gr k (-(k : ℤ)) x.2
        have hdeg : -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) := by ring
        rwa [hdeg] at h
      · have hy' : y ∈ U ⊔ V := by rw [hcompl.sup_eq_top]; trivial
        obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hy'
        have hu'k : (G.toDirectSum u' (-(k : ℤ))).1 ∈ U := hUgr u' hu' (-(k : ℤ))
        have h0 : G.form ((L ^ k) x.1.1) v' = 0 := by
          have hmem : (L ^ k) x.1.1 ∈ U := by
            rw [← hpow k x.1]; exact (((L.restrict hUL) ^ k) x.1).2
          exact hortho _ hmem v' hv'
        rw [map_add, h0, add_zero]
        obtain ⟨s, hs⟩ := G.sum_comp_eq u'
        rw [← hs, map_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hm : m = -(k : ℤ)
        · subst hm
          have hmem_gr : (⟨(G.toDirectSum u' (-(k : ℤ))).1, hu'k⟩ : U) ∈
              (G.restrict U hUgr hUsep).gr (-(k : ℤ)) :=
            (G.toDirectSum u' (-(k : ℤ))).2
          have hstep := hx ⟨⟨(G.toDirectSum u' (-(k : ℤ))).1, hu'k⟩, hmem_gr⟩
          rw [lefForm_apply] at hstep
          change G.form (((L.restrict hUL) ^ k) x.1).1 (G.toDirectSum u' (-(k : ℤ))).1 = 0 at hstep
          rwa [hpow k x.1] at hstep
        · have hLk : (L ^ k) x.1.1 ∈ G.gr (k : ℤ) := by
            have h := hL.pow_map_gr k (-(k : ℤ)) x.2
            have hdeg : -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) := by ring
            rwa [hdeg] at h
          exact G.form_graded (k : ℤ) m (by omega) _ hLk _ (G.toDirectSum u' m).2
    exact (isHardLefschetz_iff_inj G hL).mp hHR.1 k x.1.1 x.2 hx'
  · intro k x hx hne
    have hx' : (⟨x.1.1, x.2⟩ : G.gr (-(k : ℤ))) ∈ primSub G L k := by
      rw [mem_primSub_iff, ← hpow (k + 1) x.1]
      exact congrArg Subtype.val hx
    have hne' : (⟨x.1.1, x.2⟩ : G.gr (-(k : ℤ))) ≠ 0 := fun h0 ↦ by
      have hx0 : x.1.1 = 0 := congrArg Subtype.val h0
      exact hne (Subtype.ext (Subtype.ext hx0))
    have hpos := hHR.2 k ⟨x.1.1, x.2⟩ hx' hne'
    change 0 < hrSign G.parity k * G.form (((L.restrict hUL) ^ k) x.1).1 x.1.1
    rw [hpow]
    exact hpos

/-- Transport `IsHodgeRiemann` across a graded isometry with a parity-compatible sign `(-1)^m`. -/
theorem isHodgeRiemann_of_graded_isometry {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {G : GradedBilin E} {G' : GradedBilin F}
    {L : Module.End ℝ E} {L' : Module.End ℝ F}
    (e : E ≃ₗ[ℝ] F) (m : ℤ) (hpar : G'.parity = G.parity + 2 * m)
    (hgr : ∀ k : ℤ, ∀ x : E, x ∈ G.gr k ↔ e x ∈ G'.gr k)
    (hform : ∀ x y : E, G'.form (e x) (e y) = (-1 : ℝ) ^ m * G.form x y)
    (hcomm : ∀ x : E, e (L x) = L' (e x))
    (hHR : IsHodgeRiemann G L) :
    IsHodgeRiemann G' L' := by
  have hpow : ∀ k (x : E), e ((L ^ k) x) = (L' ^ k) (e x) := fun k x ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hcomm, ih, ← mul_apply_eq_comp, ← pow_succ']
  have hsign : ∀ k : ℕ, hrSign G'.parity k = (-1 : ℝ) ^ m * hrSign G.parity k := fun k ↦ by
    unfold hrSign
    rw [hpar]
    have hdiv : (G.parity + 2 * m - (k : ℤ)) / 2 = m + (G.parity - (k : ℤ)) / 2 := by omega
    rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  constructor
  · intro k y hy
    apply Subtype.ext
    have hx : e.symm y.1 ∈ G.gr (-(k : ℤ)) := (hgr _ _).mpr (by rw [e.apply_symm_apply]; exact y.2)
    have hx0 : (⟨e.symm y.1, hx⟩ : G.gr (-(k : ℤ))) = 0 := by
      refine hHR.1 k ⟨e.symm y.1, hx⟩ fun z ↦ ?_
      have hzy := hy ⟨e z.1, (hgr _ _).mp z.2⟩
      simp only [lefForm_apply] at hzy ⊢
      have h1 : G'.form ((L' ^ k) y.1) (e z.1) =
          (-1 : ℝ) ^ m * G.form ((L ^ k) (e.symm y.1)) z.1 := by
        rw [← hform, hpow, e.apply_symm_apply]
      rw [h1] at hzy
      exact (mul_eq_zero.mp hzy).resolve_left (zpow_ne_zero m (by norm_num))
    have h0 : e.symm y.1 = 0 := congrArg Subtype.val hx0
    simpa [h0] using (e.apply_symm_apply y.1).symm
  · intro k y hy hne
    have hx : e.symm y.1 ∈ G.gr (-(k : ℤ)) := (hgr _ _).mpr (by rw [e.apply_symm_apply]; exact y.2)
    have hxprim : (⟨e.symm y.1, hx⟩ : G.gr (-(k : ℤ))) ∈ primSub G L k := by
      rw [mem_primSub_iff]
      apply e.injective
      rw [hpow, e.apply_symm_apply, map_zero]
      exact hy
    have hxne : (⟨e.symm y.1, hx⟩ : G.gr (-(k : ℤ))) ≠ 0 := fun h0 ↦ by
      apply hne; apply Subtype.ext
      have h1 : e.symm y.1 = 0 := congrArg Subtype.val h0
      simpa [h1] using (e.apply_symm_apply y.1).symm
    have hpos := hHR.2 k ⟨e.symm y.1, hx⟩ hxprim hxne
    simp only [lefForm_apply] at hpos ⊢
    rw [hsign k]
    have h1 : G'.form ((L' ^ k) y.1) y.1 =
        (-1 : ℝ) ^ m * G.form ((L ^ k) (e.symm y.1)) (e.symm y.1) := by
      conv_lhs => rw [← e.apply_symm_apply y.1, ← hpow]
      exact hform _ _
    rw [h1]
    have hmul : (-1 : ℝ) ^ m * hrSign G.parity k *
        ((-1 : ℝ) ^ m * G.form ((L ^ k) (e.symm y.1)) (e.symm y.1)) =
        (((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m)) *
          (hrSign G.parity k * G.form ((L ^ k) (e.symm y.1)) (e.symm y.1)) := by ring
    rw [hmul, hsq, one_mul]
    exact hpos

end GradedLefschetz

end SoergelKL
