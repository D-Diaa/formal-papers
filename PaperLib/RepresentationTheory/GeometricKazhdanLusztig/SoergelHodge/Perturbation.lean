module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.SoergelHodge.Lefschetz

/-!
# Hyperbolic Graded Bilinear Spaces and the Tiny-`ε` Perturbation Theorem

Given a finite-dimensional graded bilinear space `(E, G)` and commuting Lefschetz operators
`L₀, C` with `IsHodgeRiemann G L₀`, this file proves that the hyperbolic extension
`E(+1) ⊕ E(-1)` (modeled on `E × E` with form `G.form a b' + G.form b a'`) satisfies
`IsHodgeRiemann` for the perturbed Lefschetz operator `L_hyp(ε)(a, b) = (L₀ a + ε C² b, ε a + L₀ b)`
for all sufficiently small `ε > 0`.

This is the linear-algebraic engine behind Step 1 of the Elias--Williamson induction (proving
Hodge--Riemann on `B_u ⊗ B_s` for an ample class close to the `s`-wall).
-/

@[expose] public section

open Finset Module QuadraticMap

namespace SoergelKL

section HyperbolicPerturbation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private lemma sigPos_of_equiv {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {Q : QuadraticForm ℝ A} {Q' : QuadraticForm ℝ B}
    (e : A ≃ₗ[ℝ] B) (he : ∀ x, Q' (e x) = Q x) :
    sigPos Q = sigPos Q' :=
  QuadraticMap.Equivalent.sigPos_eq ⟨⟨e, he⟩⟩

/-- Hyperbolic graded bilinear space `E(+1) ⊕ E(-1)` modeled on `E × E`, with parity `G.parity + 1`
and hyperbolic form `B_hyp((a, b), (a', b')) = G.form a b' + G.form b a'`. -/
def hypGradedBilin (G : GradedBilin E) : GradedBilin (E × E) where
  gr k := (G.gr (k + 1)).prod (G.gr (k - 1))
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      rintro ⟨a, b⟩ ⟨ha, hb⟩ hrest
      have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top G.gr).mp
        G.isInternal).1
      have ha0 : a = 0 := by
        have hdisj := iSupIndep_def.mp hind (i + 1)
        rw [Submodule.disjoint_def] at hdisj
        refine hdisj a ha ?_
        have hmap := Submodule.mem_map_of_mem (f := LinearMap.fst ℝ E E) hrest
        simp only [Submodule.map_iSup] at hmap
        have hle : (⨆ j, ⨆ (_ : j ≠ i),
            Submodule.map (LinearMap.fst ℝ E E) ((G.gr (j + 1)).prod (G.gr (j - 1)))) ≤
            ⨆ k, ⨆ (_ : k ≠ i + 1), G.gr k := by
          refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
          have hne : j + 1 ≠ i + 1 := by omega
          refine le_iSup_of_le (j + 1) (le_iSup_of_le hne ?_)
          rintro _ ⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩
          exact hu
        exact hle hmap
      have hb0 : b = 0 := by
        have hdisj := iSupIndep_def.mp hind (i - 1)
        rw [Submodule.disjoint_def] at hdisj
        refine hdisj b hb ?_
        have hmap := Submodule.mem_map_of_mem (f := LinearMap.snd ℝ E E) hrest
        simp only [Submodule.map_iSup] at hmap
        have hle : (⨆ j, ⨆ (_ : j ≠ i),
            Submodule.map (LinearMap.snd ℝ E E) ((G.gr (j + 1)).prod (G.gr (j - 1)))) ≤
            ⨆ k, ⨆ (_ : k ≠ i - 1), G.gr k := by
          refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
          have hne : j - 1 ≠ i - 1 := by omega
          refine le_iSup_of_le (j - 1) (le_iSup_of_le hne ?_)
          rintro _ ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩
          exact hv
        exact hle hmap
      exact Prod.ext ha0 hb0
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      obtain ⟨sa, hsa⟩ := G.sum_comp_eq a
      obtain ⟨sb, hsb⟩ := G.sum_comp_eq b
      have h1 : (a, (0 : E)) ∈ ⨆ k : ℤ, (G.gr (k + 1)).prod (G.gr (k - 1)) := by
        rw [← hsa]
        have heq : (∑ k ∈ sa, (G.toDirectSum a k).1, (0 : E)) =
            ∑ k ∈ sa, ((G.toDirectSum a k).1, (0 : E)) := by
          rw [Prod.ext_iff]; simp [Prod.fst_sum, Prod.snd_sum]
        rw [heq]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        refine Submodule.mem_iSup_of_mem (k - 1) ?_
        refine ⟨?_, Submodule.zero_mem _⟩
        have hdeg : k - 1 + 1 = k := by ring
        rw [hdeg]
        exact (G.toDirectSum a k).2
      have h2 : ((0 : E), b) ∈ ⨆ k : ℤ, (G.gr (k + 1)).prod (G.gr (k - 1)) := by
        rw [← hsb]
        have heq : ((0 : E), ∑ k ∈ sb, (G.toDirectSum b k).1) =
            ∑ k ∈ sb, ((0 : E), (G.toDirectSum b k).1) := by
          rw [Prod.ext_iff]; simp [Prod.fst_sum, Prod.snd_sum]
        rw [heq]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        refine Submodule.mem_iSup_of_mem (k + 1) ?_
        refine ⟨Submodule.zero_mem _, ?_⟩
        have hdeg : k + 1 - 1 = k := by ring
        rw [hdeg]
        exact (G.toDirectSum b k).2
      have hsum : (a, b) = (a, (0 : E)) + ((0 : E), b) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem _ h1 h2
  parity := G.parity + 1
  gr_eq_bot_of_odd k hk := by
    have h1 : ¬(2 ∣ G.parity - (k + 1)) := fun h ↦ hk (by omega)
    have h2 : ¬(2 ∣ G.parity - (k - 1)) := fun h ↦ hk (by omega)
    rw [G.gr_eq_bot_of_odd (k + 1) h1, G.gr_eq_bot_of_odd (k - 1) h2]
    ext ⟨a, b⟩
    simp
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ G.form x.1 y.2 + G.form x.2 y.1
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c u ↦ by simp; ring }
      map_add' := fun u v ↦ LinearMap.ext fun y ↦ by
        change G.form (u.1 + v.1) y.2 + G.form (u.2 + v.2) y.1 =
          (G.form u.1 y.2 + G.form u.2 y.1) + (G.form v.1 y.2 + G.form v.2 y.1)
        simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c u ↦ LinearMap.ext fun y ↦ by
        change G.form (c • u.1) y.2 + G.form (c • u.2) y.1 =
          c * (G.form u.1 y.2 + G.form u.2 y.1)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  form_symm := ⟨fun x y ↦ by
    change G.form x.1 y.2 + G.form x.2 y.1 = G.form y.1 x.2 + G.form y.2 x.1
    rw [G.form_symm.eq x.1 y.2, G.form_symm.eq x.2 y.1, add_comm]⟩
  form_sep := fun x hx ↦ by
    apply Prod.ext
    · refine G.form_sep x.1 fun y ↦ ?_
      simpa using hx (0, y)
    · refine G.form_sep x.2 fun y ↦ ?_
      simpa using hx (y, 0)
  form_graded k m hkm x hx y hy := by
    change G.form x.1 y.2 + G.form x.2 y.1 = 0
    rw [G.form_graded (k + 1) (m - 1) (by omega) x.1 hx.1 y.2 hy.2,
      G.form_graded (k - 1) (m + 1) (by omega) x.2 hx.2 y.1 hy.1, add_zero]

/-- The perturbed hyperbolic Lefschetz operator `L_hyp(ε)(a, b) = (L₀ a + ε C² b, ε a + L₀ b)`. -/
def hypOp (L₀ C : Module.End ℝ E) (ε : ℝ) : Module.End ℝ (E × E) where
  toFun x := (L₀ x.1 + ε • C (C x.2), ε • x.1 + L₀ x.2)
  map_add' x y := by
    ext <;> simp [map_add, smul_add] <;> abel
  map_smul' c x := by
    ext <;> simp [map_smul, smul_add, smul_smul, mul_comm]

theorem isLefschetzOp_hypOp (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (ε : ℝ) :
    IsLefschetzOp (hypGradedBilin G) (hypOp L₀ C ε) where
  map_gr k x hx := by
    constructor
    · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ ε ?_)
      · have h := hL₀.map_gr (k + 1) x.1 hx.1
        have hdeg : k + 1 + 2 = k + 2 + 1 := by ring
        rwa [hdeg] at h
      · have h1 := hC.map_gr (k - 1) x.2 hx.2
        have h2 := hC.map_gr (k - 1 + 2) _ h1
        have hdeg : k - 1 + 2 + 2 = k + 2 + 1 := by ring
        rwa [hdeg] at h2
    · refine Submodule.add_mem _ (Submodule.smul_mem _ ε ?_) ?_
      · have hdeg : k + 1 = k + 2 - 1 := by ring
        rw [← hdeg]; exact hx.1
      · have h := hL₀.map_gr (k - 1) x.2 hx.2
        have hdeg : k - 1 + 2 = k + 2 - 1 := by ring
        rwa [hdeg] at h
  selfAdj x y := by
    change G.form (L₀ x.1 + ε • C (C x.2)) y.2 + G.form (ε • x.1 + L₀ x.2) y.1 =
      G.form x.1 (ε • y.1 + L₀ y.2) + G.form x.2 (L₀ y.1 + ε • C (C y.2))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hL₀.selfAdj x.1 y.2, hC.selfAdj (C x.2) y.2, hC.selfAdj x.2 (C y.2), hL₀.selfAdj x.2 y.1]
    ring

/-- Division-free polynomial matrix entries `(P_k(ε), R_k(ε))` such that
`(hypOp L₀ C ε)^k (a, b) = (P_k a + ε C² R_k b, ε R_k a + P_k b)`. -/
private def hypPR (L₀ C : Module.End ℝ E) (ε : ℝ) : ℕ → Module.End ℝ E × Module.End ℝ E
  | 0 => (1, 0)
  | k + 1 =>
    let pr := hypPR L₀ C ε k
    (L₀ * pr.1 + (ε ^ 2) • (C * C * pr.2), pr.1 + L₀ * pr.2)

omit [FiniteDimensional ℝ E] in
private lemma hypPR_comm (L₀ C : Module.End ℝ E) (hcomm : L₀ * C = C * L₀) (ε : ℝ) (k : ℕ) :
    (L₀ * (hypPR L₀ C ε k).1 = (hypPR L₀ C ε k).1 * L₀ ∧
      C * (hypPR L₀ C ε k).1 = (hypPR L₀ C ε k).1 * C) ∧
    (L₀ * (hypPR L₀ C ε k).2 = (hypPR L₀ C ε k).2 * L₀ ∧
      C * (hypPR L₀ C ε k).2 = (hypPR L₀ C ε k).2 * C) := by
  induction k with
  | zero => simp [hypPR]
  | succ k ih =>
    rcases ih with ⟨⟨hPL, hPC⟩, ⟨hRL, hRC⟩⟩
    have hL_C2 : L₀ * (C * C) = C * C * L₀ := by
      rw [← mul_assoc, hcomm, mul_assoc, hcomm, ← mul_assoc]
    set P := (hypPR L₀ C ε k).1
    set R := (hypPR L₀ C ε k).2
    simp only [hypPR]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h1 : L₀ * (L₀ * P) = L₀ * P * L₀ := by
        calc
          L₀ * (L₀ * P) = L₀ * (P * L₀) := by rw [hPL]
          _ = L₀ * P * L₀ := (mul_assoc _ _ _).symm
      have h2 : L₀ * (C * C * R) = C * C * R * L₀ := by
        calc
          L₀ * (C * C * R) = (L₀ * (C * C)) * R := (mul_assoc _ _ _).symm
          _ = (C * C * L₀) * R := by rw [hL_C2]
          _ = C * C * (L₀ * R) := mul_assoc _ _ _
          _ = C * C * (R * L₀) := by rw [hRL]
          _ = C * C * R * L₀ := (mul_assoc _ _ _).symm
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
    · have h1 : C * (L₀ * P) = L₀ * P * C := by
        rw [← mul_assoc, ← hcomm, mul_assoc, hPC, ← mul_assoc]
      have h2 : C * (C * C * R) = C * C * R * C := by
        calc
          C * (C * C * R) = C * C * (C * R) := by simp only [mul_assoc]
          _ = C * C * (R * C) := by rw [hRC]
          _ = C * C * R * C := by simp only [mul_assoc]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
    · have h2 : L₀ * (L₀ * R) = L₀ * R * L₀ := by
        calc
          L₀ * (L₀ * R) = L₀ * (R * L₀) := by rw [hRL]
          _ = L₀ * R * L₀ := (mul_assoc _ _ _).symm
      rw [mul_add, add_mul, hPL, h2]
    · have h2 : C * (L₀ * R) = L₀ * R * C := by
        rw [← mul_assoc, ← hcomm, mul_assoc, hRC, ← mul_assoc]
      rw [mul_add, add_mul, hPC, h2]

omit [FiniteDimensional ℝ E] in
private lemma hypOp_pow_eq (L₀ C : Module.End ℝ E) (hcomm : L₀ * C = C * L₀) (ε : ℝ) (k : ℕ)
    (a b : E) :
    ((hypOp L₀ C ε) ^ k) (a, b) =
      ((hypPR L₀ C ε k).1 a + ε • ((C * C * (hypPR L₀ C ε k).2) b),
        ε • ((hypPR L₀ C ε k).2 a) + (hypPR L₀ C ε k).1 b) := by
  induction k with
  | zero => simp [hypPR]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (L₀ ((hypPR L₀ C ε k).1 a + ε • ((C * C * (hypPR L₀ C ε k).2) b)) +
        ε • C (C (ε • (hypPR L₀ C ε k).2 a + (hypPR L₀ C ε k).1 b)),
      ε • ((hypPR L₀ C ε k).1 a + ε • ((C * C * (hypPR L₀ C ε k).2) b)) +
        L₀ (ε • (hypPR L₀ C ε k).2 a + (hypPR L₀ C ε k).1 b)) = _
    have hL_C2 : ∀ x : E, L₀ (C (C x)) = C (C (L₀ x)) := fun x ↦ by
      have h1 := congrArg (fun f : Module.End ℝ E ↦ f (C x)) hcomm
      have h2 := congrArg (fun f : Module.End ℝ E ↦ C (f x)) hcomm
      exact h1.trans h2
    ext
    · simp only [hypPR, map_add, map_smul, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.smul_apply, smul_add, smul_smul, _root_.sq, hL_C2]
      abel
    · simp only [hypPR, map_add, map_smul, LinearMap.add_apply, mul_apply_eq_comp,
        LinearMap.smul_apply, smul_add, smul_smul, _root_.sq]
      abel

private lemma hypPR_selfAdj (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (hcomm : L₀ * C = C * L₀)
    (ε : ℝ) (k : ℕ) (x y : E) :
    G.form ((hypPR L₀ C ε k).1 x) y = G.form x ((hypPR L₀ C ε k).1 y) ∧
    G.form ((hypPR L₀ C ε k).2 x) y = G.form x ((hypPR L₀ C ε k).2 y) := by
  induction k generalizing x y with
  | zero => simp [hypPR]
  | succ k ih =>
    have ⟨hPL, _⟩ := (hypPR_comm L₀ C hcomm ε k).1
    have ⟨hRL, hRC⟩ := (hypPR_comm L₀ C hcomm ε k).2
    have hPL' : ∀ z : E, L₀ ((hypPR L₀ C ε k).1 z) = (hypPR L₀ C ε k).1 (L₀ z) := fun z ↦
      congrArg (fun f : Module.End ℝ E ↦ f z) hPL
    have hRL' : ∀ z : E, L₀ ((hypPR L₀ C ε k).2 z) = (hypPR L₀ C ε k).2 (L₀ z) := fun z ↦
      congrArg (fun f : Module.End ℝ E ↦ f z) hRL
    have hL_C2R : ∀ z : E,
        C (C ((hypPR L₀ C ε k).2 z)) = (hypPR L₀ C ε k).2 (C (C z)) := fun z ↦ by
      have h1 := congrArg (fun f : Module.End ℝ E ↦ f (C z)) hRC
      have h2 := congrArg (fun f : Module.End ℝ E ↦ C (f z)) hRC
      exact h2.trans h1
    simp only [hypPR, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul]
    constructor
    · rw [hL₀.selfAdj, (ih x (L₀ y)).1, ← hPL' y, hC.selfAdj, hC.selfAdj,
        (ih x (C (C y))).2, ← hL_C2R y]
    · rw [(ih x y).1, hL₀.selfAdj, (ih x (L₀ y)).2, ← hRL' y]

private lemma hypPR_continuous (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (k : ℕ) (x y : E) :
    Continuous (fun ε : ℝ ↦ G.form ((hypPR L₀ C ε k).1 x) y) ∧
    Continuous (fun ε : ℝ ↦ G.form ((hypPR L₀ C ε k).2 x) y) := by
  induction k generalizing x y with
  | zero =>
    simp only [hypPR, one_apply_eq_self, LinearMap.zero_apply, map_zero]
    exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    simp only [hypPR, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_add,
      map_smul, smul_eq_mul]
    constructor
    · simp_rw [hL₀.selfAdj, hC.selfAdj]
      exact (ih x (L₀ y)).1.add ((continuous_id.pow 2).mul (ih x (C (C y))).2)
    · simp_rw [hL₀.selfAdj]
      exact (ih x y).1.add (ih x (L₀ y)).2

omit [FiniteDimensional ℝ E] in
private lemma hypPR_zero (L₀ C : Module.End ℝ E) :
    ∀ k : ℕ, (hypPR L₀ C 0 k).1 = L₀ ^ k ∧
      (k = 0 ∧ (hypPR L₀ C 0 k).2 = 0 ∨
        ∃ m : ℕ, k = m + 1 ∧ (hypPR L₀ C 0 k).2 = ((m + 1 : ℕ) : ℝ) • (L₀ ^ m)) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ k ih =>
    rcases ih with ⟨hP, hR⟩
    have hP' : (hypPR L₀ C 0 (k + 1)).1 = L₀ ^ (k + 1) := by
      change L₀ * (hypPR L₀ C 0 k).1 + (0 : ℝ) ^ 2 • (C * C * (hypPR L₀ C 0 k).2) = L₀ ^ (k + 1)
      rw [hP, zero_pow (by norm_num : 2 ≠ 0), zero_smul, add_zero, pow_succ']
    refine ⟨hP', Or.inr ⟨k, rfl, ?_⟩⟩
    change (hypPR L₀ C 0 k).1 + L₀ * (hypPR L₀ C 0 k).2 = _
    rcases hR with ⟨rfl, hR0⟩ | ⟨m, rfl, hRm⟩
    · rw [hP, hR0, mul_zero, add_zero]; simp
    · rw [hP, hRm, mul_smul_comm, ← pow_succ']
      push_cast
      simp only [add_smul, one_smul]
      abel

/-- Rescaled symmetric bilinear form on `(hypGradedBilin G).gr (-k)` that agrees up to a positive
factor `ε` and the rescaling `(a, b) ↦ (a, ε b)` with `lefForm (hypGradedBilin G) (hypOp L₀ C ε) k`
for all `ε > 0`, while remaining smooth and nondegenerate at `ε = 0`. -/
private def rescaledForm (G : GradedBilin E) (L₀ C : Module.End ℝ E) (k : ℕ) (ε : ℝ) :
    LinearMap.BilinForm ℝ ((hypGradedBilin G).gr (-(k : ℤ))) where
  toFun x :=
    { toFun := fun y ↦
        G.form ((hypPR L₀ C ε k).2 x.1.1) y.1.1 +
        G.form ((hypPR L₀ C ε k).1 x.1.1) y.1.2 +
        G.form ((hypPR L₀ C ε k).1 x.1.2) y.1.1 +
        ε ^ 2 * G.form ((C * C * (hypPR L₀ C ε k).2) x.1.2) y.1.2
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  map_add' u v := by ext y; simp; ring
  map_smul' c u := by ext y; simp; ring

private lemma rescaledForm_isSymm (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (hcomm : L₀ * C = C * L₀)
    (k : ℕ) (ε : ℝ) :
    LinearMap.BilinForm.IsSymm (rescaledForm G L₀ C k ε) := by
  refine ⟨fun x y ↦ ?_⟩
  change G.form ((hypPR L₀ C ε k).2 x.1.1) y.1.1 +
      G.form ((hypPR L₀ C ε k).1 x.1.1) y.1.2 +
      G.form ((hypPR L₀ C ε k).1 x.1.2) y.1.1 +
      ε ^ 2 * G.form ((C * C * (hypPR L₀ C ε k).2) x.1.2) y.1.2 =
    G.form ((hypPR L₀ C ε k).2 y.1.1) x.1.1 +
      G.form ((hypPR L₀ C ε k).1 y.1.1) x.1.2 +
      G.form ((hypPR L₀ C ε k).1 y.1.2) x.1.1 +
      ε ^ 2 * G.form ((C * C * (hypPR L₀ C ε k).2) y.1.2) x.1.2
  have h1 := (hypPR_selfAdj G hL₀ hC hcomm ε k x.1.1 y.1.1).2
  have h2 := (hypPR_selfAdj G hL₀ hC hcomm ε k x.1.1 y.1.2).1
  have h3 := (hypPR_selfAdj G hL₀ hC hcomm ε k x.1.2 y.1.1).1
  have h4 : G.form ((C * C * (hypPR L₀ C ε k).2) x.1.2) y.1.2 =
      G.form ((C * C * (hypPR L₀ C ε k).2) y.1.2) x.1.2 := by
    have ⟨_, hRC⟩ := (hypPR_comm L₀ C hcomm ε k).2
    have hcommC2 : ∀ z : E,
        C (C ((hypPR L₀ C ε k).2 z)) = (hypPR L₀ C ε k).2 (C (C z)) := fun z ↦ by
      have ha := congrArg (fun f : Module.End ℝ E ↦ f (C z)) hRC
      have hb := congrArg (fun f : Module.End ℝ E ↦ C (f z)) hRC
      exact hb.trans ha
    simp only [mul_apply_eq_comp]
    rw [hC.selfAdj, hC.selfAdj, (hypPR_selfAdj G hL₀ hC hcomm ε k _ _).2,
      ← hcommC2 y.1.2, G.form_symm.eq]
  rw [h1, h2, h3, h4, G.form_symm.eq x.1.1, G.form_symm.eq x.1.1, G.form_symm.eq x.1.2]
  ring

private lemma rescaledForm_continuous (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (k : ℕ)
    (x y : (hypGradedBilin G).gr (-(k : ℤ))) :
    Continuous (fun ε : ℝ ↦ rescaledForm G L₀ C k ε x y) := by
  have h1 := (hypPR_continuous G hL₀ hC k x.1.1 y.1.1).2
  have h2 := (hypPR_continuous G hL₀ hC k x.1.1 y.1.2).1
  have h3 := (hypPR_continuous G hL₀ hC k x.1.2 y.1.1).1
  have h4 : Continuous (fun ε : ℝ ↦ G.form ((C * C * (hypPR L₀ C ε k).2) x.1.2) y.1.2) := by
    have heq : (fun ε : ℝ ↦ G.form ((C * C * (hypPR L₀ C ε k).2) x.1.2) y.1.2) =
        fun ε : ℝ ↦ G.form ((hypPR L₀ C ε k).2 x.1.2) (C (C y.1.2)) := funext fun ε ↦ by
      simp only [mul_apply_eq_comp]
      rw [hC.selfAdj, hC.selfAdj]
    rw [heq]
    exact (hypPR_continuous G hL₀ hC k x.1.2 (C (C y.1.2))).2
  exact ((h1.add h2).add h3).add ((continuous_id.pow 2).mul h4)

private lemma lefForm_hypOp_equiv_rescaled (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hcomm : L₀ * C = C * L₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).SeparatingLeft ↔
      (rescaledForm G L₀ C k ε).SeparatingLeft) ∧
    sigPos (lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).toQuadraticMap =
      sigPos (rescaledForm G L₀ C k ε).toQuadraticMap := by
  let φ : (hypGradedBilin G).gr (-(k : ℤ)) ≃ₗ[ℝ] (hypGradedBilin G).gr (-(k : ℤ)) :=
    { toFun := fun x ↦ ⟨(x.1.1, ε • x.1.2), ⟨x.2.1, Submodule.smul_mem _ ε x.2.2⟩⟩
      invFun := fun x ↦ ⟨(x.1.1, ε⁻¹ • x.1.2), ⟨x.2.1, Submodule.smul_mem _ ε⁻¹ x.2.2⟩⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (smul_add ε a.1.2 b.1.2))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (by simp [smul_smul, mul_comm]))
      left_inv := fun a ↦ Subtype.ext (Prod.ext rfl (by
        simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hε)]))
      right_inv := fun a ↦ Subtype.ext (Prod.ext rfl (by
        simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hε)])) }
  have hrel : ∀ x y : (hypGradedBilin G).gr (-(k : ℤ)),
      lefForm (hypGradedBilin G) (hypOp L₀ C ε) k (φ x) (φ y) =
        ε * rescaledForm G L₀ C k ε x y := by
    intro x y
    change G.form (((hypOp L₀ C ε) ^ k) (x.1.1, ε • x.1.2)).1 (ε • y.1.2) +
        G.form (((hypOp L₀ C ε) ^ k) (x.1.1, ε • x.1.2)).2 y.1.1 = _
    rw [hypOp_pow_eq L₀ C hcomm ε k]
    simp only [rescaledForm, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  constructor
  · constructor
    · intro hsep x hx
      apply φ.injective
      rw [map_zero]
      refine hsep (φ x) fun y ↦ ?_
      rw [← φ.apply_symm_apply y, hrel, hx (φ.symm y), mul_zero]
    · intro hsep x hx
      have hx0 : φ.symm x = 0 := by
        refine hsep (φ.symm x) fun y ↦ ?_
        have h := hx (φ y)
        rw [← φ.apply_symm_apply x, hrel] at h
        exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hε)
      simpa [hx0] using (φ.apply_symm_apply x).symm
  · have hsig := sigPos_of_equiv φ
      (Q := ε • (rescaledForm G L₀ C k ε).toQuadraticMap)
      (Q' := (lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).toQuadraticMap)
      (fun x ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, smul_apply, smul_eq_mul]
        exact hrel x x)
    rw [← hsig, sigPos_smul_pos _ hε]

private lemma finrank_submodule_prod (U V : Submodule ℝ E) :
    Module.finrank ℝ (U.prod V : Submodule ℝ (E × E)) =
      Module.finrank ℝ U + Module.finrank ℝ V := by
  let e : (U.prod V : Submodule ℝ (E × E)) ≃ₗ[ℝ] U × V :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- Telescoping formula for `hrSigPosBound` of `hypGradedBilin G` at `k = m + 1`. -/
private lemma hrSigPosBound_hyp_succ (G : GradedBilin E) {L₀ : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hHL : IsHardLefschetz G L₀)
    {N : ℕ} (hN : ∀ r : ℤ, (N : ℤ) < |r| → G.gr r = ⊥) :
    ∀ (M m : ℕ), N + 1 < m + 2 * M →
      hrSigPosBound (hypGradedBilin G) M (m + 1) =
        if hrSign G.parity m = 1 then Module.finrank ℝ (G.gr (-(m : ℤ)))
        else Module.finrank ℝ (G.gr (-((m + 2 : ℕ) : ℤ))) := by
  have hle_dim : ∀ r : ℕ, Module.finrank ℝ (G.gr (-((r + 2 : ℕ) : ℤ))) ≤
      Module.finrank ℝ (G.gr (-(r : ℤ))) := fun r ↦ by
    have h := finrank_primSub G hL₀ hHL r; omega
  have hdim_hyp : ∀ r : ℕ, Module.finrank ℝ ((hypGradedBilin G).gr (-((r + 1 : ℕ) : ℤ))) =
      Module.finrank ℝ (G.gr (-(r : ℤ))) + Module.finrank ℝ (G.gr (-((r + 2 : ℕ) : ℤ))) := by
    intro r
    have h1 : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
    have h2 : -((r + 1 : ℕ) : ℤ) - 1 = -((r + 2 : ℕ) : ℤ) := by push_cast; ring
    change Module.finrank ℝ ((G.gr (-((r + 1 : ℕ) : ℤ) + 1)).prod
      (G.gr (-((r + 1 : ℕ) : ℤ) - 1))) = _
    rw [h1, h2, finrank_submodule_prod]
  have hprim_hyp : ∀ r : ℕ, primDim (hypGradedBilin G) (r + 1) =
      Module.finrank ℝ (G.gr (-(r : ℤ))) - Module.finrank ℝ (G.gr (-((r + 4 : ℕ) : ℤ))) := by
    intro r
    rw [primDim_def]
    have hstep : r + 1 + 2 = (r + 2) + 1 := by omega
    have h4 : (r + 2) + 2 = r + 4 := by omega
    rw [hstep, hdim_hyp r, hdim_hyp (r + 2), h4]
    have hle1 := hle_dim r
    have hle2 := hle_dim (r + 2)
    rw [h4] at hle2
    omega
  have hsign_eq : ∀ r : ℕ,
      hrSign (hypGradedBilin G).parity (r + 1) = hrSign G.parity r :=
    fun r ↦ hrSign_add_one_succ G.parity r
  intro M
  induction M with
  | zero =>
    intro m hm
    have hbot1 : G.gr (-(m : ℤ)) = ⊥ := hN _ (by rw [abs_neg, Int.abs_natCast]; omega)
    have hbot2 : G.gr (-((m + 2 : ℕ) : ℤ)) = ⊥ := hN _ (by rw [abs_neg, Int.abs_natCast]; omega)
    have hfin1 : Module.finrank ℝ (G.gr (-(m : ℤ))) = 0 := by rw [hbot1, finrank_bot]
    have hfin2 : Module.finrank ℝ (G.gr (-((m + 2 : ℕ) : ℤ))) = 0 := by rw [hbot2, finrank_bot]
    rw [hrSigPosBound_zero, hfin1, hfin2, ite_self]
  | succ M ih =>
    intro m hm
    rw [hrSigPosBound_step (hypGradedBilin G) M (m + 1), hsign_eq m, hprim_hyp m]
    have hih := ih (m + 2) (by omega)
    have hstep_eq : m + 1 + 2 = (m + 2) + 1 := by omega
    have h4 : (m + 2) + 2 = m + 4 := by omega
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    rw [hstep_eq, hih, h4]
    rcases hrSign_eq_one_or_neg_one G.parity m with h1 | hm1
    · have hnext : hrSign G.parity (m + 2) = -1 := by rw [hrSign_add_two, h1]
      simp only [h1, hnext, hne, ↓reduceIte]
      have hle1 := hle_dim m
      have hle2 := hle_dim (m + 2)
      rw [h4] at hle2
      omega
    · have hnext : hrSign G.parity (m + 2) = 1 := by rw [hrSign_add_two, hm1]; norm_num
      simp only [hm1, hnext, hne, ↓reduceIte, zero_add]

/-- Expected `hrSigPosBound` of `hypGradedBilin G` at `k = 0`. -/
private lemma hrSigPosBound_hyp_zero (G : GradedBilin E) {L₀ : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hHL : IsHardLefschetz G L₀)
    {N : ℕ} (hN : ∀ r : ℤ, (N : ℤ) < |r| → G.gr r = ⊥) :
    hrSigPosBound (hypGradedBilin G) (N + 2) 0 = Module.finrank ℝ (G.gr (-1)) := by
  rw [hrSigPosBound_step (hypGradedBilin G) (N + 1) 0]
  have h2 := hrSigPosBound_hyp_succ G hL₀ hHL hN (N + 1) 1 (by omega)
  rw [zero_add]
  change (if hrSign (G.parity + 1) 0 = 1 then primDim (hypGradedBilin G) 0 else 0) +
    hrSigPosBound (hypGradedBilin G) (N + 1) 2 = _
  rw [h2]
  have hprim0 : primDim (hypGradedBilin G) 0 =
      Module.finrank ℝ (G.gr (-1)) - Module.finrank ℝ (G.gr (-3)) := by
    rw [primDim_def]
    have h0 : Module.finrank ℝ ((hypGradedBilin G).gr (-((0 : ℕ) : ℤ))) =
        Module.finrank ℝ (G.gr (-1)) + Module.finrank ℝ (G.gr (-1)) := by
      change Module.finrank ℝ ((G.gr (-((0 : ℕ) : ℤ) + 1)).prod
        (G.gr (-((0 : ℕ) : ℤ) - 1))) = _
      rw [finrank_submodule_prod]
      have ha : -((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
      have hb : -((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [ha, hb, ← finrank_gr_neg_eq G 1]
    have h2' : Module.finrank ℝ ((hypGradedBilin G).gr (-((0 + 2 : ℕ) : ℤ))) =
        Module.finrank ℝ (G.gr (-1)) + Module.finrank ℝ (G.gr (-3)) := by
      change Module.finrank ℝ ((G.gr (-((0 + 2 : ℕ) : ℤ) + 1)).prod
        (G.gr (-((0 + 2 : ℕ) : ℤ) - 1))) = _
      rw [finrank_submodule_prod]
      have ha : -((0 + 2 : ℕ) : ℤ) + 1 = -1 := by norm_num
      have hb : -((0 + 2 : ℕ) : ℤ) - 1 = -3 := by norm_num
      rw [ha, hb]
    rw [h0, h2']
    omega
  have hsign0 : hrSign (G.parity + 1) 0 = -hrSign G.parity 1 := hrSign_add_one_zero G.parity
  have h1c : -((1 : ℕ) : ℤ) = -1 := by norm_num
  have h3c : -((1 + 2 : ℕ) : ℤ) = -3 := by norm_num
  have hle : Module.finrank ℝ (G.gr (-3)) ≤ Module.finrank ℝ (G.gr (-1)) := by
    have h := finrank_primSub G hL₀ hHL 1
    have hle' : Module.finrank ℝ (G.gr (-((1 + 2 : ℕ) : ℤ))) ≤
        Module.finrank ℝ (G.gr (-((1 : ℕ) : ℤ))) := by omega
    rwa [h1c, h3c] at hle'
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rw [hprim0, hsign0, h1c, h3c]
  rcases hrSign_eq_one_or_neg_one G.parity 1 with h1 | hm1
  · simp only [h1, hne, ↓reduceIte, zero_add]
  · simp only [hm1, neg_neg, hne, ↓reduceIte]
    omega

/-- At `ε = 0` and `k = 0`, `rescaledForm` is nondegenerate with `sigPos = finrank (G.gr (-1))`. -/
private lemma rescaledForm_zero_at_zero (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hHR : IsHodgeRiemann G L₀) :
    (rescaledForm G L₀ C 0 0).SeparatingLeft ∧
    sigPos (rescaledForm G L₀ C 0 0).toQuadraticMap = Module.finrank ℝ (G.gr (-1)) := by
  let F := G.gr (-1) × G.gr (-1)
  let f : F →ₗ[ℝ] (hypGradedBilin G).gr (-(0 : ℤ)) :=
    { toFun := fun p ↦ ⟨(L₀ (p.1.1 + p.2.1), p.1.1 - p.2.1), by
        constructor
        · have h := hL₀.map_gr (-1) (p.1.1 + p.2.1) (Submodule.add_mem _ p.1.2 p.2.2)
          have hdeg : (-1 : ℤ) + 2 = -(0 : ℤ) + 1 := by ring
          rwa [hdeg] at h
        · have hdeg : -(0 : ℤ) - 1 = (-1 : ℤ) := by ring
          rw [hdeg]
          exact Submodule.sub_mem _ p.1.2 p.2.2⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext
        (by change L₀ ((a.1.1 + b.1.1) + (a.2.1 + b.2.1)) =
              L₀ (a.1.1 + a.2.1) + L₀ (b.1.1 + b.2.1)
            rw [← map_add]; congr 1; abel)
        (by change (a.1.1 + b.1.1) - (a.2.1 + b.2.1) =
              (a.1.1 - a.2.1) + (b.1.1 - b.2.1)
            abel))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext
        (by change L₀ (c • a.1.1 + c • a.2.1) = c • L₀ (a.1.1 + a.2.1)
            rw [← smul_add, map_smul])
        (by change c • a.1.1 - c • a.2.1 = c • (a.1.1 - a.2.1)
            rw [smul_sub])) }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h0
    have h1 : L₀ (u.1 + v.1) = 0 := congrArg (fun z ↦ z.1.1) h0
    have h2 : u.1 - v.1 = 0 := congrArg (fun z ↦ z.1.2) h0
    have huv : u.1 = v.1 := sub_eq_zero.mp h2
    have hL2 : (L₀ ^ 1) (u.1 + v.1) = 0 := by simpa using h1
    have hsum0 : u.1 + v.1 = 0 :=
      (isHardLefschetz_iff_inj G hL₀).mp hHR.1 1 _ (Submodule.add_mem _ u.2 v.2) hL2
    have hu0 : u.1 = 0 := by
      have h2u : (2 : ℝ) • u.1 = 0 := by rw [two_smul, ← huv] at *; exact hsum0
      exact (smul_eq_zero.mp h2u).resolve_left (by norm_num)
    have hv0 : v.1 = 0 := huv.symm.trans hu0
    exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0)
  have hdim : Module.finrank ℝ F = Module.finrank ℝ ((hypGradedBilin G).gr (-(0 : ℤ))) := by
    rw [Module.finrank_prod]
    change Module.finrank ℝ (G.gr (-1)) + Module.finrank ℝ (G.gr (-1)) =
      Module.finrank ℝ ((G.gr (-(0 : ℤ) + 1)).prod (G.gr (-(0 : ℤ) - 1)))
    rw [finrank_submodule_prod]
    have ha : -(0 : ℤ) + 1 = 1 := by ring
    have hb : -(0 : ℤ) - 1 = -1 := by ring
    rw [ha, hb, ← finrank_gr_neg_eq G 1]
  let e : F ≃ₗ[ℝ] (hypGradedBilin G).gr (-(0 : ℤ)) :=
    LinearEquiv.ofBijective f
      ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfinj⟩
  let B0 : LinearMap.BilinForm ℝ F :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            2 * lefForm G L₀ 1 x.1 y.1 + (-2) * lefForm G L₀ 1 x.2 y.2
          map_add' := fun a b ↦ by
            change 2 * lefForm G L₀ 1 x.1 (a.1 + b.1) + (-2) * lefForm G L₀ 1 x.2 (a.2 + b.2) = _
            simp only [map_add]; ring
          map_smul' := fun c a ↦ by
            change 2 * lefForm G L₀ 1 x.1 (c • a.1) + (-2) * lefForm G L₀ 1 x.2 (c • a.2) =
              c * (2 * lefForm G L₀ 1 x.1 a.1 + (-2) * lefForm G L₀ 1 x.2 a.2)
            simp only [map_smul, smul_eq_mul]; ring }
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
        change 2 * lefForm G L₀ 1 (a.1 + b.1) y.1 + (-2) * lefForm G L₀ 1 (a.2 + b.2) y.2 =
          (2 * lefForm G L₀ 1 a.1 y.1 + (-2) * lefForm G L₀ 1 a.2 y.2) +
            (2 * lefForm G L₀ 1 b.1 y.1 + (-2) * lefForm G L₀ 1 b.2 y.2)
        simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c a ↦ LinearMap.ext fun y ↦ by
        change 2 * lefForm G L₀ 1 (c • a.1) y.1 + (-2) * lefForm G L₀ 1 (c • a.2) y.2 =
          c * (2 * lefForm G L₀ 1 a.1 y.1 + (-2) * lefForm G L₀ 1 a.2 y.2)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  have hrel : ∀ x y : F, rescaledForm G L₀ C 0 0 (e x) (e y) = B0 x y := by
    intro ⟨u, v⟩ ⟨u', v'⟩
    change G.form ((hypPR L₀ C 0 0).2 (L₀ (u.1 + v.1))) (L₀ (u'.1 + v'.1)) +
        G.form ((hypPR L₀ C 0 0).1 (L₀ (u.1 + v.1))) (u'.1 - v'.1) +
        G.form ((hypPR L₀ C 0 0).1 (u.1 - v.1)) (L₀ (u'.1 + v'.1)) +
        0 ^ 2 * _ = 2 * G.form ((L₀ ^ 1) u.1) u'.1 + (-2) * G.form ((L₀ ^ 1) v.1) v'.1
    simp only [hypPR, LinearMap.zero_apply, one_apply_eq_self, map_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, zero_add, pow_one, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply]
    rw [← hL₀.selfAdj u.1 u'.1, ← hL₀.selfAdj u.1 v'.1, ← hL₀.selfAdj v.1 u'.1,
      ← hL₀.selfAdj v.1 v'.1]
    ring
  have hB0_symm : LinearMap.BilinForm.IsSymm B0 := ⟨fun x y ↦ by
    change 2 * lefForm G L₀ 1 x.1 y.1 + (-2) * lefForm G L₀ 1 x.2 y.2 =
      2 * lefForm G L₀ 1 y.1 x.1 + (-2) * lefForm G L₀ 1 y.2 x.2
    rw [(lefForm_isSymm G hL₀ 1).eq x.1 y.1, (lefForm_isSymm G hL₀ 1).eq x.2 y.2]⟩
  have hB0_sep : B0.SeparatingLeft := fun ⟨u, v⟩ h ↦ by
    have hu : u = 0 := hHR.1 1 u fun u' ↦ by
      have h1 := h (u', 0)
      change 2 * lefForm G L₀ 1 u u' + (-2) * lefForm G L₀ 1 v 0 = 0 at h1
      simp only [map_zero, mul_zero, add_zero] at h1
      linarith
    have hv : v = 0 := hHR.1 1 v fun v' ↦ by
      have h1 := h (0, v')
      change 2 * lefForm G L₀ 1 u 0 + (-2) * lefForm G L₀ 1 v v' = 0 at h1
      simp only [map_zero, mul_zero, zero_add] at h1
      linarith
    exact Prod.ext hu hv
  have hsep : (rescaledForm G L₀ C 0 0).SeparatingLeft := fun x hx ↦ by
    have h0 : e.symm x = 0 := hB0_sep (e.symm x) fun y ↦ by
      rw [← hrel, e.apply_symm_apply]
      exact hx (e y)
    simpa [h0] using (e.apply_symm_apply x).symm
  refine ⟨hsep, ?_⟩
  rw [← sigPos_of_equiv e (Q := B0.toQuadraticMap) (Q' := (rescaledForm G L₀ C 0 0).toQuadraticMap)
    (fun x ↦ hrel x x)]
  let U : Submodule ℝ F := LinearMap.range (LinearMap.inl ℝ (G.gr (-1)) (G.gr (-1)))
  let V : Submodule ℝ F := LinearMap.range (LinearMap.inr ℝ (G.gr (-1)) (G.gr (-1)))
  have hcompl : IsCompl U V := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have ha : a = 0 := (congrArg Prod.fst hb).symm
      simp [ha]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ _
      have hsum : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  have hortho : ∀ u ∈ U, ∀ v ∈ V, B0 u v = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change 2 * lefForm G L₀ 1 a 0 + (-2) * lefForm G L₀ 1 0 b = 0
    simp
  rw [← (sigPos_add_of_isCompl_ortho hB0_symm hcompl hortho).1]
  let eU : G.gr (-1) ≃ₗ[ℝ] U :=
    LinearEquiv.ofInjective (LinearMap.inl ℝ (G.gr (-1)) (G.gr (-1)))
      (fun a b h ↦ congrArg Prod.fst h)
  let eV : G.gr (-1) ≃ₗ[ℝ] V :=
    LinearEquiv.ofInjective (LinearMap.inr ℝ (G.gr (-1)) (G.gr (-1)))
      (fun a b h ↦ congrArg Prod.snd h)
  have hsigU : sigPos (B0.toQuadraticMap.restrict U) = sigPos (lefForm G L₀ 1).toQuadraticMap := by
    rw [← sigPos_of_equiv eU (Q := (2 : ℝ) • (lefForm G L₀ 1).toQuadraticMap)
      (Q' := B0.toQuadraticMap.restrict U) (fun a ↦ by
        change 2 * lefForm G L₀ 1 a a + (-2) * lefForm G L₀ 1 0 0 =
          2 * lefForm G L₀ 1 a a
        simp)]
    exact sigPos_smul_pos _ (by norm_num)
  have hsigV : sigPos (B0.toQuadraticMap.restrict V) = sigNeg (lefForm G L₀ 1).toQuadraticMap := by
    rw [← sigPos_of_equiv eV (Q := (-2 : ℝ) • (lefForm G L₀ 1).toQuadraticMap)
      (Q' := B0.toQuadraticMap.restrict V) (fun b ↦ by
        change 2 * lefForm G L₀ 1 0 0 + (-2) * lefForm G L₀ 1 b b =
          (-2) * lefForm G L₀ 1 b b
        simp)]
    exact sigPos_smul_neg _ (by norm_num)
  rw [hsigU, hsigV]
  exact sigPos_add_sigNeg_of_separatingLeft (lefForm G L₀ 1) (lefForm_isSymm G hL₀ 1) (hHR.1 1)

/-- At `ε = 0` and `k = m + 1`, `rescaledForm` is nondegenerate with `sigPos` matching
`hrSigPosBound (hypGradedBilin G) (N + 2) (m + 1)`. -/
private lemma rescaledForm_zero_at_succ (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hHR : IsHodgeRiemann G L₀) (m : ℕ) :
    (rescaledForm G L₀ C (m + 1) 0).SeparatingLeft ∧
    sigPos (rescaledForm G L₀ C (m + 1) 0).toQuadraticMap =
      (if hrSign G.parity m = 1 then primDim G m else 0) +
        Module.finrank ℝ (G.gr (-((m + 2 : ℕ) : ℤ))) := by
  let r : ℝ := ((m + 1 : ℕ) : ℝ)
  have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  let P := primSub G L₀ m
  let Q := G.gr (-((m + 2 : ℕ) : ℤ))
  let F := (P × Q) × Q
  have hdeg1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
  have hdeg2 : -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
  let f : F →ₗ[ℝ] (hypGradedBilin G).gr (-((m + 1 : ℕ) : ℤ)) :=
    { toFun := fun x ↦
        ⟨(x.1.1.1.1 + L₀ (x.1.2.1 - r⁻¹ • x.2.1), x.2.1), by
          constructor
          · rw [hdeg1]
            refine Submodule.add_mem _ x.1.1.1.2 ?_
            have h := hL₀.map_gr (-((m + 2 : ℕ) : ℤ)) _
              (Submodule.sub_mem _ x.1.2.2 (Submodule.smul_mem _ r⁻¹ x.2.2))
            have hstep : -((m + 2 : ℕ) : ℤ) + 2 = -(m : ℤ) := by push_cast; ring
            rwa [hstep] at h
          · rw [hdeg2]; exact x.2.2⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext (by
        change (a.1.1.1.1 + b.1.1.1.1) +
            L₀ ((a.1.2.1 + b.1.2.1) - r⁻¹ • (a.2.1 + b.2.1)) =
          (a.1.1.1.1 + L₀ (a.1.2.1 - r⁻¹ • a.2.1)) +
            (b.1.1.1.1 + L₀ (b.1.2.1 - r⁻¹ • b.2.1))
        rw [smul_add, show (a.1.2.1 + b.1.2.1) - (r⁻¹ • a.2.1 + r⁻¹ • b.2.1) =
          (a.1.2.1 - r⁻¹ • a.2.1) + (b.1.2.1 - r⁻¹ • b.2.1) by abel, map_add]
        abel) rfl)
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext (by
        change c • a.1.1.1.1 + L₀ (c • a.1.2.1 - r⁻¹ • (c • a.2.1)) =
          c • (a.1.1.1.1 + L₀ (a.1.2.1 - r⁻¹ • a.2.1))
        rw [smul_comm r⁻¹ c a.2.1, ← smul_sub, map_smul, smul_add]) rfl) }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨p, u⟩, v⟩ h0
    have hv : v.1 = 0 := congrArg (fun z ↦ z.1.2) h0
    have h1 : p.1.1 + L₀ (u.1 - r⁻¹ • v.1) = 0 := congrArg (fun z ↦ z.1.1) h0
    rw [hv, smul_zero, sub_zero] at h1
    have hdisj := (lefschetz_decomp_step G hL₀ hHR.1 m).1.disjoint
    have hp_mem : p.1 ∈ LinearMap.range (lefStepMap G hL₀ m) := by
      refine ⟨-u, Subtype.ext ?_⟩
      change L₀ (-u.1) = p.1.1
      rw [map_neg]
      exact (add_eq_zero_iff_neg_eq.mp (by rw [add_comm]; exact h1))
    have hp0 : p.1 = 0 := Submodule.disjoint_def.mp hdisj p.1 p.2 hp_mem
    have hp0' : p.1.1 = 0 := congrArg Subtype.val hp0
    have hLu0 : L₀ u.1 = 0 := by rw [hp0', zero_add] at h1; exact h1
    have hu0 : u.1 = 0 := hHR.1.inj_step hL₀ m u.2 hLu0
    exact Prod.ext (Prod.ext (Subtype.ext hp0) (Subtype.ext hu0)) (Subtype.ext hv)
  have hdim : Module.finrank ℝ F =
      Module.finrank ℝ ((hypGradedBilin G).gr (-((m + 1 : ℕ) : ℤ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_primSub G hL₀ hHR.1 m]
    change Module.finrank ℝ (G.gr (-(m : ℤ))) + Module.finrank ℝ (G.gr (-((m + 2 : ℕ) : ℤ))) =
      Module.finrank ℝ ((G.gr (-((m + 1 : ℕ) : ℤ) + 1)).prod
        (G.gr (-((m + 1 : ℕ) : ℤ) - 1)))
    rw [hdeg1, hdeg2, finrank_submodule_prod]
  let e : F ≃ₗ[ℝ] (hypGradedBilin G).gr (-((m + 1 : ℕ) : ℤ)) :=
    LinearEquiv.ofBijective f
      ⟨hfinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hfinj⟩
  let B0 : LinearMap.BilinForm ℝ F :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            r * lefForm G L₀ m x.1.1.1 y.1.1.1 +
            r * lefForm G L₀ (m + 2) x.1.2 y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) x.2 y.2
          map_add' := fun a b ↦ by
            change r * lefForm G L₀ m x.1.1.1 (a.1.1.1 + b.1.1.1) +
                r * lefForm G L₀ (m + 2) x.1.2 (a.1.2 + b.1.2) +
                (-r⁻¹) * lefForm G L₀ (m + 2) x.2 (a.2 + b.2) = _
            simp only [map_add]; ring
          map_smul' := fun c a ↦ by
            change r * lefForm G L₀ m x.1.1.1 (c • a.1.1.1) +
                r * lefForm G L₀ (m + 2) x.1.2 (c • a.1.2) +
                (-r⁻¹) * lefForm G L₀ (m + 2) x.2 (c • a.2) =
              c * (r * lefForm G L₀ m x.1.1.1 a.1.1.1 +
                r * lefForm G L₀ (m + 2) x.1.2 a.1.2 +
                (-r⁻¹) * lefForm G L₀ (m + 2) x.2 a.2)
            simp only [map_smul, smul_eq_mul]; ring }
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
        change r * lefForm G L₀ m (a.1.1.1 + b.1.1.1) y.1.1.1 +
            r * lefForm G L₀ (m + 2) (a.1.2 + b.1.2) y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) (a.2 + b.2) y.2 =
          (r * lefForm G L₀ m a.1.1.1 y.1.1.1 + r * lefForm G L₀ (m + 2) a.1.2 y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) a.2 y.2) +
          (r * lefForm G L₀ m b.1.1.1 y.1.1.1 + r * lefForm G L₀ (m + 2) b.1.2 y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) b.2 y.2)
        simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c a ↦ LinearMap.ext fun y ↦ by
        change r * lefForm G L₀ m (c • a.1.1.1) y.1.1.1 +
            r * lefForm G L₀ (m + 2) (c • a.1.2) y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) (c • a.2) y.2 =
          c * (r * lefForm G L₀ m a.1.1.1 y.1.1.1 + r * lefForm G L₀ (m + 2) a.1.2 y.1.2 +
            (-r⁻¹) * lefForm G L₀ (m + 2) a.2 y.2)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  have hrel : ∀ x y : F, rescaledForm G L₀ C (m + 1) 0 (e x) (e y) = B0 x y := by
    rintro ⟨⟨p, u⟩, v⟩ ⟨⟨p', u'⟩, v'⟩
    obtain ⟨hP0, hR0⟩ := hypPR_zero L₀ C (m + 1)
    have hR0' : (hypPR L₀ C 0 (m + 1)).2 = r • (L₀ ^ m) := by
      rcases hR0 with ⟨habs, _⟩ | ⟨k, hk, hval⟩
      · exact absurd habs (Nat.succ_ne_zero m)
      · have hkm : k = m := Nat.succ.inj hk.symm
        subst hkm; exact hval
    change G.form ((hypPR L₀ C 0 (m + 1)).2 (p.1.1 + L₀ (u.1 - r⁻¹ • v.1)))
        (p'.1.1 + L₀ (u'.1 - r⁻¹ • v'.1)) +
      G.form ((hypPR L₀ C 0 (m + 1)).1 (p.1.1 + L₀ (u.1 - r⁻¹ • v.1))) v'.1 +
      G.form ((hypPR L₀ C 0 (m + 1)).1 v.1) (p'.1.1 + L₀ (u'.1 - r⁻¹ • v'.1)) +
      0 ^ 2 * _ =
      r * G.form ((L₀ ^ m) p.1.1) p'.1.1 + r * G.form ((L₀ ^ (m + 2)) u.1) u'.1 +
        (-r⁻¹) * G.form ((L₀ ^ (m + 2)) v.1) v'.1
    rw [hP0, hR0', zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    set c := u.1 - r⁻¹ • v.1
    set c' := u'.1 - r⁻¹ • v'.1
    have hp0 : (L₀ ^ (m + 1)) p.1.1 = 0 := p.2
    have hp'0 : (L₀ ^ (m + 1)) p'.1.1 = 0 := p'.2
    have hL1 : (L₀ ^ m) (L₀ c) = (L₀ ^ (m + 1)) c := by
      rw [pow_succ, mul_apply_eq_comp]
    have hL2 : (L₀ ^ (m + 1)) (L₀ c) = (L₀ ^ (m + 2)) c := by
      conv_rhs => rw [pow_succ, mul_apply_eq_comp]
    have hcp1 : G.form ((L₀ ^ m) p.1.1) (L₀ c') = 0 := by
      rw [← hL₀.selfAdj, ← mul_apply_eq_comp, ← pow_succ', hp0, map_zero, LinearMap.zero_apply]
    have hcp2 : G.form ((L₀ ^ (m + 1)) c) p'.1.1 = 0 := by
      rw [hL₀.pow_selfAdj, hp'0, map_zero]
    have hcp3 : G.form ((L₀ ^ (m + 1)) v.1) p'.1.1 = 0 := by
      rw [hL₀.pow_selfAdj, hp'0, map_zero]
    have hcc : G.form ((L₀ ^ (m + 1)) c) (L₀ c') = G.form ((L₀ ^ (m + 2)) c) c' := by
      rw [← hL₀.selfAdj, ← mul_apply_eq_comp, ← pow_succ']
    have hvc : G.form ((L₀ ^ (m + 1)) v.1) (L₀ c') = G.form ((L₀ ^ (m + 2)) v.1) c' := by
      rw [← hL₀.selfAdj, ← mul_apply_eq_comp, ← pow_succ']
    simp only [LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply, smul_eq_mul,
      hL1, hL2, hp0, hcp1, hcp2, hcp3, hcc, hvc, mul_zero, add_zero, zero_add]
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_ne
    have hmul2 : r * (r⁻¹ * r⁻¹) = r⁻¹ := by rw [← mul_assoc, hmul, one_mul]
    have hcc' : G.form ((L₀ ^ (m + 2)) c) c' =
        G.form ((L₀ ^ (m + 2)) u.1) u'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) u.1) v'.1 -
          r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) u'.1 +
          r⁻¹ * r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1 := by
      simp only [c, c', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hcv' : G.form ((L₀ ^ (m + 2)) c) v'.1 =
        G.form ((L₀ ^ (m + 2)) u.1) v'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1 := by
      simp only [c, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hvc' : G.form ((L₀ ^ (m + 2)) v.1) c' =
        G.form ((L₀ ^ (m + 2)) v.1) u'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1 := by
      simp only [c', map_sub, map_smul, smul_eq_mul]
    rw [hcc', hcv', hvc']
    calc
      r * G.form ((L₀ ^ m) p.1.1) p'.1.1 +
          r * (G.form ((L₀ ^ (m + 2)) u.1) u'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) u.1) v'.1 -
            r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) u'.1 +
            r⁻¹ * r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1) +
          (G.form ((L₀ ^ (m + 2)) u.1) v'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1) +
          (G.form ((L₀ ^ (m + 2)) v.1) u'.1 - r⁻¹ * G.form ((L₀ ^ (m + 2)) v.1) v'.1)
        = r * G.form ((L₀ ^ m) p.1.1) p'.1.1 + r * G.form ((L₀ ^ (m + 2)) u.1) u'.1 +
            (1 - r * r⁻¹) * G.form ((L₀ ^ (m + 2)) u.1) v'.1 +
            (1 - r * r⁻¹) * G.form ((L₀ ^ (m + 2)) v.1) u'.1 +
            (r * (r⁻¹ * r⁻¹) - 2 * r⁻¹) * G.form ((L₀ ^ (m + 2)) v.1) v'.1 := by ring
      _ = r * G.form ((L₀ ^ m) p.1.1) p'.1.1 + r * G.form ((L₀ ^ (m + 2)) u.1) u'.1 +
            (-r⁻¹) * G.form ((L₀ ^ (m + 2)) v.1) v'.1 := by
          rw [hmul, hmul2]; ring
  have hB0_symm : LinearMap.BilinForm.IsSymm B0 := ⟨fun x y ↦ by
    change r * lefForm G L₀ m x.1.1.1 y.1.1.1 + r * lefForm G L₀ (m + 2) x.1.2 y.1.2 +
        (-r⁻¹) * lefForm G L₀ (m + 2) x.2 y.2 =
      r * lefForm G L₀ m y.1.1.1 x.1.1.1 + r * lefForm G L₀ (m + 2) y.1.2 x.1.2 +
        (-r⁻¹) * lefForm G L₀ (m + 2) y.2 x.2
    rw [(lefForm_isSymm G hL₀ m).eq, (lefForm_isSymm G hL₀ (m + 2)).eq x.1.2,
      (lefForm_isSymm G hL₀ (m + 2)).eq x.2]⟩
  have hsep_P : (LinearMap.BilinForm.restrict (lefForm G L₀ m) P).SeparatingLeft := fun p hp ↦ by
    by_contra hne
    have hpos := hHR.2 m p.1 p.2 (fun h0 ↦ hne (Subtype.ext h0))
    have h0 : lefForm G L₀ m p.1 p.1 = 0 := hp p
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hB0_sep : B0.SeparatingLeft := fun ⟨⟨p, u⟩, v⟩ h ↦ by
    have hp : p = 0 := hsep_P p fun p' ↦ by
      have h1 := h ((p', 0), 0)
      change r * lefForm G L₀ m p.1 p'.1 + r * lefForm G L₀ (m + 2) u 0 +
        (-r⁻¹) * lefForm G L₀ (m + 2) v 0 = 0 at h1
      simp only [map_zero, mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr_ne
    have hu : u = 0 := hHR.1 (m + 2) u fun u' ↦ by
      have h1 := h ((0, u'), 0)
      change r * lefForm G L₀ m p.1 0 + r * lefForm G L₀ (m + 2) u u' +
        (-r⁻¹) * lefForm G L₀ (m + 2) v 0 = 0 at h1
      simp only [map_zero, mul_zero, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr_ne
    have hv : v = 0 := hHR.1 (m + 2) v fun v' ↦ by
      have h1 := h ((0, 0), v')
      change r * lefForm G L₀ m p.1 0 + r * lefForm G L₀ (m + 2) u 0 +
        (-r⁻¹) * lefForm G L₀ (m + 2) v v' = 0 at h1
      simp only [map_zero, mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (inv_ne_zero hr_ne))
    exact Prod.ext (Prod.ext hp hu) hv
  have hsep : (rescaledForm G L₀ C (m + 1) 0).SeparatingLeft := fun x hx ↦ by
    have h0 : e.symm x = 0 := hB0_sep (e.symm x) fun y ↦ by
      rw [← hrel, e.apply_symm_apply]
      exact hx (e y)
    simpa [h0] using (e.apply_symm_apply x).symm
  refine ⟨hsep, ?_⟩
  rw [← sigPos_of_equiv e (Q := B0.toQuadraticMap)
    (Q' := (rescaledForm G L₀ C (m + 1) 0).toQuadraticMap) (fun x ↦ hrel x x)]
  let U₁ : Submodule ℝ F := LinearMap.range (LinearMap.inl ℝ (P × Q) Q)
  let V₁ : Submodule ℝ F := LinearMap.range (LinearMap.inr ℝ (P × Q) Q)
  have hcompl₁ : IsCompl U₁ V₁ := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have ha : a = 0 := (congrArg Prod.fst hb).symm
      simp [ha]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ _
      have hsum : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  have hortho₁ : ∀ a ∈ U₁, ∀ b ∈ V₁, B0 a b = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change r * lefForm G L₀ m a.1.1 0 + r * lefForm G L₀ (m + 2) a.2 0 +
      (-r⁻¹) * lefForm G L₀ (m + 2) 0 b = 0
    simp
  rw [← (sigPos_add_of_isCompl_ortho hB0_symm hcompl₁ hortho₁).1]
  let eV₁ : Q ≃ₗ[ℝ] V₁ :=
    LinearEquiv.ofInjective (LinearMap.inr ℝ (P × Q) Q) (fun a b h ↦ congrArg Prod.snd h)
  have hsigV₁ : sigPos (B0.toQuadraticMap.restrict V₁) =
      sigNeg (lefForm G L₀ (m + 2)).toQuadraticMap := by
    rw [← sigPos_of_equiv eV₁ (Q := (-r⁻¹) • (lefForm G L₀ (m + 2)).toQuadraticMap)
      (Q' := B0.toQuadraticMap.restrict V₁) (fun b ↦ by
        change r * lefForm G L₀ m 0 0 + r * lefForm G L₀ (m + 2) 0 0 +
          (-r⁻¹) * lefForm G L₀ (m + 2) b b = (-r⁻¹) * lefForm G L₀ (m + 2) b b
        simp)]
    exact sigPos_smul_neg _ (neg_lt_zero.mpr (inv_pos.mpr hr_pos))
  let B1 : LinearMap.BilinForm ℝ (P × Q) :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            r * lefForm G L₀ m x.1.1 y.1.1 + r * lefForm G L₀ (m + 2) x.2 y.2
          map_add' := fun a b ↦ by
            change r * lefForm G L₀ m x.1.1 (a.1.1 + b.1.1) +
                r * lefForm G L₀ (m + 2) x.2 (a.2 + b.2) = _
            simp only [map_add]; ring
          map_smul' := fun c a ↦ by
            change r * lefForm G L₀ m x.1.1 (c • a.1.1) +
                r * lefForm G L₀ (m + 2) x.2 (c • a.2) =
              c * (r * lefForm G L₀ m x.1.1 a.1.1 + r * lefForm G L₀ (m + 2) x.2 a.2)
            simp only [map_smul, smul_eq_mul]; ring }
      map_add' := fun a b ↦ LinearMap.ext fun y ↦ by
        change r * lefForm G L₀ m (a.1.1 + b.1.1) y.1.1 +
            r * lefForm G L₀ (m + 2) (a.2 + b.2) y.2 =
          (r * lefForm G L₀ m a.1.1 y.1.1 + r * lefForm G L₀ (m + 2) a.2 y.2) +
          (r * lefForm G L₀ m b.1.1 y.1.1 + r * lefForm G L₀ (m + 2) b.2 y.2)
        simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c a ↦ LinearMap.ext fun y ↦ by
        change r * lefForm G L₀ m (c • a.1.1) y.1.1 +
            r * lefForm G L₀ (m + 2) (c • a.2) y.2 =
          c * (r * lefForm G L₀ m a.1.1 y.1.1 + r * lefForm G L₀ (m + 2) a.2 y.2)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  let eU₁ : (P × Q) ≃ₗ[ℝ] U₁ :=
    LinearEquiv.ofInjective (LinearMap.inl ℝ (P × Q) Q) (fun a b h ↦ congrArg Prod.fst h)
  have hsigU₁ : sigPos (B0.toQuadraticMap.restrict U₁) = sigPos B1.toQuadraticMap := by
    symm
    exact sigPos_of_equiv eU₁ (Q := B1.toQuadraticMap)
      (Q' := B0.toQuadraticMap.restrict U₁) (fun a ↦ by
        change r * lefForm G L₀ m a.1.1 a.1.1 + r * lefForm G L₀ (m + 2) a.2 a.2 +
          (-r⁻¹) * lefForm G L₀ (m + 2) 0 0 =
          r * lefForm G L₀ m a.1.1 a.1.1 + r * lefForm G L₀ (m + 2) a.2 a.2
        simp)
  let U₂ : Submodule ℝ (P × Q) := LinearMap.range (LinearMap.inl ℝ P Q)
  let V₂ : Submodule ℝ (P × Q) := LinearMap.range (LinearMap.inr ℝ P Q)
  have hB1_symm : LinearMap.BilinForm.IsSymm B1 := ⟨fun x y ↦ by
    change r * lefForm G L₀ m x.1.1 y.1.1 + r * lefForm G L₀ (m + 2) x.2 y.2 =
      r * lefForm G L₀ m y.1.1 x.1.1 + r * lefForm G L₀ (m + 2) y.2 x.2
    rw [(lefForm_isSymm G hL₀ m).eq, (lefForm_isSymm G hL₀ (m + 2)).eq]⟩
  have hcompl₂ : IsCompl U₂ V₂ := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have ha : a = 0 := (congrArg Prod.fst hb).symm
      simp [ha]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ _
      have hsum : (a, b) = (a, 0) + (0, b) := by ext <;> simp
      rw [hsum]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  have hortho₂ : ∀ a ∈ U₂, ∀ b ∈ V₂, B1 a b = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change r * lefForm G L₀ m a.1 0 + r * lefForm G L₀ (m + 2) 0 b = 0
    simp
  let eU₂ : P ≃ₗ[ℝ] U₂ :=
    LinearEquiv.ofInjective (LinearMap.inl ℝ P Q) (fun a b h ↦ congrArg Prod.fst h)
  let eV₂ : Q ≃ₗ[ℝ] V₂ :=
    LinearEquiv.ofInjective (LinearMap.inr ℝ P Q) (fun a b h ↦ congrArg Prod.snd h)
  have hsigU₂ : sigPos (B1.toQuadraticMap.restrict U₂) =
      sigPos ((lefForm G L₀ m).toQuadraticMap.restrict P) := by
    rw [← sigPos_of_equiv eU₂ (Q := r • ((lefForm G L₀ m).toQuadraticMap.restrict P))
      (Q' := B1.toQuadraticMap.restrict U₂) (fun p ↦ by
        change r * lefForm G L₀ m p.1 p.1 + r * lefForm G L₀ (m + 2) 0 0 =
          r * lefForm G L₀ m p.1 p.1
        simp)]
    exact sigPos_smul_pos _ hr_pos
  have hsigV₂ : sigPos (B1.toQuadraticMap.restrict V₂) =
      sigPos (lefForm G L₀ (m + 2)).toQuadraticMap := by
    rw [← sigPos_of_equiv eV₂ (Q := r • (lefForm G L₀ (m + 2)).toQuadraticMap)
      (Q' := B1.toQuadraticMap.restrict V₂) (fun q ↦ by
        change r * lefForm G L₀ m 0 0 + r * lefForm G L₀ (m + 2) q q =
          r * lefForm G L₀ (m + 2) q q
        simp)]
    exact sigPos_smul_pos _ hr_pos
  have hsigP : sigPos ((lefForm G L₀ m).toQuadraticMap.restrict P) =
      if hrSign G.parity m = 1 then primDim G m else 0 := by
    have hdimP : Module.finrank ℝ P = primDim G m := by
      have h := finrank_primSub G hL₀ hHR.1 m
      change Module.finrank ℝ (primSub G L₀ m) = primDim G m
      rw [primDim_def]; omega
    have hsumP := sigPos_add_sigNeg_of_separatingLeft
      (LinearMap.BilinForm.restrict (lefForm G L₀ m) P)
      ((lefForm_isSymm G hL₀ m).restrict P) hsep_P
    have hres : (LinearMap.BilinForm.restrict (lefForm G L₀ m) P).toQuadraticMap =
        (lefForm G L₀ m).toQuadraticMap.restrict P := by
      ext x; rfl
    rw [hres] at hsumP
    rcases hrSign_eq_one_or_neg_one G.parity m with h1 | hm1
    · rw [h1, ite_eq_left rfl, ← hdimP, ← posDef_iff_sigPos_eq_finrank]
      intro p hp
      have hpos := hHR.2 m p.1 p.2 (fun h0 ↦ hp (Subtype.ext h0))
      rw [h1, one_mul] at hpos
      exact hpos
    · rw [hm1, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
      have hnd : (-((lefForm G L₀ m).toQuadraticMap.restrict P)).PosDef := by
        intro p hp
        have hpos := hHR.2 m p.1 p.2 (fun h0 ↦ hp (Subtype.ext h0))
        rw [hm1] at hpos
        change -(lefForm G L₀ m p.1 p.1) > 0
        linarith
      have hneg := (negDef_iff_sigNeg_eq_finrank _).mp hnd
      omega
  rw [hsigU₁, hsigV₁, ← (sigPos_add_of_isCompl_ortho hB1_symm hcompl₂ hortho₂).1,
    hsigU₂, hsigV₂, hsigP, add_assoc,
    sigPos_add_sigNeg_of_separatingLeft (lefForm G L₀ (m + 2))
      (lefForm_isSymm G hL₀ (m + 2)) (hHR.1 (m + 2))]

/-- **Hyperbolic Tiny-`ε` Perturbation Theorem**: if `IsHodgeRiemann G L₀` holds and `L₀, C` are
commuting Lefschetz operators on `G`, then for all sufficiently small `ε > 0`,
`IsHodgeRiemann (hypGradedBilin G) (hypOp L₀ C ε)` holds. -/
theorem exists_pos_isHodgeRiemann_hyp (G : GradedBilin E) {L₀ C : Module.End ℝ E}
    (hL₀ : IsLefschetzOp G L₀) (hC : IsLefschetzOp G C) (hcomm : L₀ * C = C * L₀)
    (hHR : IsHodgeRiemann G L₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → IsHodgeRiemann (hypGradedBilin G) (hypOp L₀ C ε) := by
  obtain ⟨N, hN⟩ := exists_gr_eq_bot_of_gt G
  have hN_hyp : ∀ m : ℤ, ((N + 1 : ℕ) : ℤ) < |m| → (hypGradedBilin G).gr m = ⊥ := by
    intro m hm
    have h1 : G.gr (m + 1) = ⊥ := hN (m + 1) (by
      rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg (by omega : 0 ≤ m + 1)]
        rw [abs_of_nonneg h] at hm; omega
      · rw [abs_of_neg h] at hm
        rcases le_or_gt 0 (m + 1) with h' | h'
        · omega
        · rw [abs_of_neg h']; omega)
    have h2 : G.gr (m - 1) = ⊥ := hN (m - 1) (by
      rcases le_or_gt 0 m with h | h
      · rw [abs_of_nonneg h] at hm
        rcases le_or_gt 0 (m - 1) with h' | h'
        · rw [abs_of_nonneg h']; omega
        · omega
      · rw [abs_of_neg h] at hm
        rw [abs_of_neg (by omega)]; omega)
    change (G.gr (m + 1)).prod (G.gr (m - 1)) = ⊥
    rw [h1, h2]; ext ⟨a, b⟩; simp
  have h0_info : ∀ k : ℕ, (rescaledForm G L₀ C k 0).SeparatingLeft ∧
      sigPos (rescaledForm G L₀ C k 0).toQuadraticMap =
        hrSigPosBound (hypGradedBilin G) (N + 2) k := by
    intro k
    cases k with
    | zero =>
      obtain ⟨hsep, hsig⟩ := rescaledForm_zero_at_zero G hL₀ hHR
      exact ⟨hsep, hsig.trans (hrSigPosBound_hyp_zero G hL₀ hHR.1 hN).symm⟩
    | succ m =>
      obtain ⟨hsep, hsig⟩ := rescaledForm_zero_at_succ G hL₀ hHR m
      refine ⟨hsep, hsig.trans ?_⟩
      rw [hrSigPosBound_hyp_succ G hL₀ hHR.1 hN (N + 2) m (by omega)]
      split_ifs
      · have h := finrank_primSub G hL₀ hHR.1 m
        rw [primDim_def]; omega
      · simp
  have hloc : ∀ k : Fin (N + 2), ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, |ε - 0| < δ →
        (rescaledForm G L₀ C k.1 ε).SeparatingLeft ∧
        sigPos (rescaledForm G L₀ C k.1 ε).toQuadraticMap =
          hrSigPosBound (hypGradedBilin G) (N + 2) k.1 := by
    intro k
    obtain ⟨δ, hδ, h⟩ := exists_pos_forall_sigPos_eq
      (B := rescaledForm G L₀ C k.1)
      (fun ε ↦ rescaledForm_isSymm G hL₀ hC hcomm k.1 ε)
      (fun x y ↦ (rescaledForm_continuous G hL₀ hC k.1 x y).continuousAt)
      (h0_info k.1).1
    exact ⟨δ, hδ, fun ε hε ↦ ⟨(h ε hε).1, (h ε hε).2.trans (h0_info k.1).2⟩⟩
  choose δ hδ_pos hδ_spec using hloc
  have hne : (Finset.univ : Finset (Fin (N + 2))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let ε₀ : ℝ := Finset.univ.inf' hne δ
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hδ_pos k
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hall : ∀ k : ℕ,
      (lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).SeparatingLeft ∧
      sigPos (lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).toQuadraticMap =
        hrSigPosBound (hypGradedBilin G) (N + 2) k := by
    intro k
    by_cases hk : k < N + 2
    · have hlt : |ε - 0| < δ ⟨k, hk⟩ := by
        rw [sub_zero, abs_of_pos hε_pos]
        exact lt_of_lt_of_le hε_lt (Finset.inf'_le δ (Finset.mem_univ ⟨k, hk⟩))
      obtain ⟨hsep_r, hsig_r⟩ := hδ_spec ⟨k, hk⟩ ε hlt
      obtain ⟨hsep_iff, hsig_eq⟩ := lefForm_hypOp_equiv_rescaled G hcomm k hε_pos
      exact ⟨hsep_iff.mpr hsep_r, hsig_eq.trans hsig_r⟩
    · have hbot : (hypGradedBilin G).gr (-(k : ℤ)) = ⊥ :=
        hN_hyp _ (by rw [abs_neg, Int.abs_natCast]; omega)
      constructor
      · intro x _
        apply Subtype.ext
        have hx : x.1 ∈ (⊥ : Submodule ℝ (E × E)) := hbot ▸ x.2
        simpa using hx
      · have hle := sigPos_le_finrank
          (lefForm (hypGradedBilin G) (hypOp L₀ C ε) k).toQuadraticMap
        have hfin : Module.finrank ℝ ((hypGradedBilin G).gr (-(k : ℤ))) = 0 := by
          rw [hbot, finrank_bot]
        rw [hfin] at hle
        have hzero_rhs : hrSigPosBound (hypGradedBilin G) (N + 2) k = 0 :=
          hrSigPosBound_eq_zero_of_gt (hypGradedBilin G) hN_hyp (by omega)
        rw [Nat.eq_zero_of_le_zero hle, hzero_rhs]
  exact (isHodgeRiemann_iff_sigPos (hypGradedBilin G) (isLefschetzOp_hypOp G hL₀ hC ε)
    (fun k ↦ (hall k).1) hN_hyp).mpr (fun k ↦ (hall k).2)

end HyperbolicPerturbation

end SoergelKL
