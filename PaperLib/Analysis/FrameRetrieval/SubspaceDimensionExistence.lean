module

public import PaperLib.Analysis.FrameRetrieval.SubspacePhaseRetrieval

import PaperLib.Analysis.FrameRetrieval.SubspaceDimensionBounds
import PaperLib.Analysis.FrameRetrieval.SixPlanesRetrieval
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.Matrix

/-!
# Subspace Phase Retrieval Existence and Minimal Counts

Existence of real subspace phase-retrieving families of size `2 * n - 1` with prescribed subspace
dimensions `0 < r i < n` via Sard's theorem, together with the minimal count function
`InnerProductSpace.RealSubspacePhaseRetrievalMinCount` and low-dimensional exact values and bounds.

## Main declarations

- `InnerProductSpace.RealSubspacePhaseRetrievalMinCount`: minimum proper nonzero subspace count.
- `InnerProductSpace.realSubspacePhaseRetrievalMinCount_def`: definitional equation.
- `InnerProductSpace.exists_doesSubspacePhaseRetrieval_finrank_eq`: `2 * n - 1` existence theorem.
- `InnerProductSpace.realSubspacePhaseRetrievalMinCount_le_two_mul_sub_one`: bound `≤ 2 * n - 1`.
- `InnerProductSpace.realSubspacePhaseRetrievalMinCount_two_eq_three`: exact value `3` in `ℝ^2`.
- `InnerProductSpace.realSubspacePhaseRetrievalMinCount_three_eq_five`: exact value `5` in `ℝ^3`.
- `InnerProductSpace.realSubspacePhaseRetrievalMinCount_four_le_six`: upper bound `≤ 6` in `ℝ^4`.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

/-! ### Minimal subspace phase retrieval count -/

/-- Minimum number of proper nonzero subspaces in `ℝ^n` that perform real subspace phase
retrieval. -/
noncomputable def RealSubspacePhaseRetrievalMinCount (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
    (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) ∧
      DoesSubspacePhaseRetrieval ℝ W}

/-- Definitional equation for `InnerProductSpace.RealSubspacePhaseRetrievalMinCount`. -/
theorem realSubspacePhaseRetrievalMinCount_def (n : ℕ) :
    RealSubspacePhaseRetrievalMinCount n =
      sInf {m : ℕ | ∃ W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) ∧
          DoesSubspacePhaseRetrieval ℝ W} := by
  rfl

/-! ### Reduced row echelon basis and linear algebra helpers -/

private lemma exists_rref_basis {ι : Type*} [Finite ι]
    (S : Submodule ℝ (ι → ℝ)) {k : ℕ} (hk : Module.finrank ℝ S = k) :
    ∃ (σ : Fin k ↪ ι) (u : Fin k → (ι → ℝ)),
      (∀ j, u j ∈ S) ∧ Submodule.span ℝ (Set.range u) = S ∧
        (∀ j l, u j (σ l) = if j = l then 1 else 0) := by
  let _ := Fintype.ofFinite ι; classical
  let d := Fintype.card ι; let e := Fintype.equivFin ι
  let φ : (ι → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v j ↦ v (e.symm j), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun w x ↦ w (e x),
      left_inv := fun v ↦ by funext x; simp, right_inv := fun w ↦ by funext j; simp }
  let b := Module.finBasisOfFinrankEq ℝ S hk
  let v : Fin k → (Fin d → ℝ) := fun j ↦ φ (b j : ι → ℝ)
  have hv_li : LinearIndependent ℝ v :=
    (b.linearIndependent.map' S.subtype S.ker_subtype).map' φ.toLinearMap φ.ker
  let M : Matrix (Fin k) (Fin d) ℝ := Matrix.of v
  let L := List.ofFn M; let rr := TauCeti.rowReduce L
  have hlen : rr.length = k := (TauCeti.length_rowReduce_ofFn M).trans
    (by simpa using (show LinearIndependent ℝ M.row from hv_li).rank_matrix)
  let g : Fin k ≃ Fin rr.length := finCongr hlen.symm
  let σ : Fin k ↪ ι := ⟨fun l ↦ e.symm (rr.get (g l)).1, fun l₁ l₂ h ↦
    g.injective ((TauCeti.strictMono_fst_get_rowReduce L).injective (e.symm.injective h))⟩
  let u : Fin k → (ι → ℝ) := fun j ↦ φ.symm (rr.get (g j)).2
  have hspan_rr : Submodule.span ℝ (Set.range (fun i : Fin rr.length ↦ (rr.get i).2)) =
      Submodule.span ℝ (Set.range v) := by
    rw [show Set.range (fun i : Fin rr.length ↦ (rr.get i).2) = {w | w ∈ rr.map Prod.snd} from
      Set.ext fun w ↦ by
        simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_map]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨rr.get i, List.get_mem _ _, hi⟩,
          fun ⟨_, hp, hw⟩ ↦ by obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp; exact ⟨i, hi ▸ hw⟩⟩,
      ← show {w | w ∈ L} = Set.range v from Set.ext fun w ↦ List.mem_ofFn' v w]
    exact TauCeti.span_rowReduce L
  have hspan_u : Submodule.span ℝ (Set.range u) = S := by
    rw [show Set.range u = Set.range (φ.symm.toLinearMap ∘ fun j ↦ (rr.get (g j)).2) from rfl,
      Set.range_comp, ← Submodule.map_span,
      show Set.range (fun j ↦ (rr.get (g j)).2) = Set.range ((fun i ↦ (rr.get i).2) ∘ g) from rfl,
      g.surjective.range_comp, hspan_rr,
      show Set.range v = Set.range (φ.toLinearMap ∘ fun j ↦ (b j : ι → ℝ)) from rfl,
      Set.range_comp, ← Submodule.map_span, ← Submodule.map_comp,
      show φ.symm.toLinearMap ∘ₛₗ φ.toLinearMap = LinearMap.id from by ext w x; simp,
      Submodule.map_id]
    have hb := congrArg (Submodule.map S.subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hb
  refine ⟨σ, u, fun j ↦ hspan_u ▸ Submodule.subset_span ⟨j, rfl⟩, hspan_u, fun j l ↦ ?_⟩
  rw [show u j (σ l) = (rr.get (g j)).2 (rr.get (g l)).1 by simp [u, σ, φ]]
  split_ifs with hjl
  · subst hjl; exact TauCeti.rowReduce_self L (List.get_mem rr (g j))
  · exact TauCeti.rowReduce_eq_zero_of_ne L (List.get_mem rr (g j)) (List.get_mem rr (g l))
      fun heq ↦ hjl (g.injective ((TauCeti.strictMono_fst_get_rowReduce L).injective heq)).symm

private lemma linearIndependent_iff_exists_submatrix_det_ne_zero {k n : ℕ}
    (v : Fin k → (Fin n → ℝ)) :
    LinearIndependent ℝ v ↔ ∃ σ : Fin k ↪ Fin n, (Matrix.of fun j l ↦ v j (σ l)).det ≠ 0 := by
  constructor
  · intro hv; let S := Submodule.span ℝ (Set.range v)
    obtain ⟨σ, u, huS, -, hu_kr⟩ := exists_rref_basis S (by simpa [S] using finrank_span_eq_card hv)
    refine ⟨σ, fun hdet ↦ ?_⟩
    let N : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l ↦ v j (σ l)
    obtain ⟨c, hc0, hNc⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := N)).mpr hdet
    let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ l : Fin k, w (σ l) * c l,
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib],
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
    have hfS : ∀ w ∈ S, f w = 0 := fun w hw ↦ Submodule.span_induction
      (fun _ ⟨j, hj⟩ ↦ by subst hj; simpa [f, N, Matrix.mulVec, dotProduct] using congrFun hNc j)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [f.map_add, h₁, h₂, add_zero])
      (fun _ _ _ h₁ ↦ by rw [f.map_smul, h₁, smul_zero]) hw
    exact hc0 (funext fun j ↦ by simpa [f, hu_kr] using hfS (u j) (huS j))
  · rintro ⟨σ, hdet⟩
    let proj : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun w l ↦ w (σ l), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact LinearIndependent.of_comp proj
      (Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun j l ↦ v j (σ l)) hdet)

private lemma finrank_map_eq_of_disjoint {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] (f : M →ₗ[ℝ] N) (V : Submodule ℝ M)
    (hdisj : Disjoint V (LinearMap.ker f)) : Module.finrank ℝ (V.map f) = Module.finrank ℝ V := by
  have hker : LinearMap.ker (f.domRestrict V) = ⊥ := by
    ext ⟨v, hv⟩; simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun h ↦ (Submodule.mem_bot ℝ).mp (hdisj.le_bot ⟨hv, h⟩), fun h ↦ by simp [h]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  rw [show LinearMap.range (f.domRestrict V) = V.map f from by ext y; simp [Submodule.mem_map],
    hker, finrank_bot, add_zero] at h; exact h

private lemma finrank_ortho_subspace {n ri : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hS : Module.finrank ℝ S = ri) {z : Fin n → ℝ} (hzS : z ∈ S)
    (hz_pos : ∑ k : Fin n, z k * z k ≠ 0) :
    ∃ V : Submodule ℝ (Fin n → ℝ),
      Module.finrank ℝ V = ri - 1 ∧ V ≤ S ∧ (∀ v ∈ V, ∑ k : Fin n, v k * z k = 0) := by
  let φ : S →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ k : Fin n, v.1 k * z k,
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun r ↦
    ⟨(r / φ ⟨z, hzS⟩) • ⟨z, hzS⟩, by
      rw [φ.map_smul, smul_eq_mul, div_mul_cancel₀ _ (show φ ⟨z, hzS⟩ ≠ 0 from hz_pos)]⟩
  have hker : Module.finrank ℝ (LinearMap.ker φ) = ri - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hS] at h; omega
  exact ⟨(LinearMap.ker φ).map S.subtype, by rw [Submodule.finrank_map_subtype_eq, hker],
    fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2, fun _ ⟨_, hv, hv'⟩ ↦ hv' ▸ hv⟩

private lemma exists_coords_of_dot_ortho_and_rref {n ri : ℕ} (hri : 0 < ri)
    (S : Submodule ℝ (Fin n → ℝ)) (hS : Module.finrank ℝ S = ri)
    {v₀ : Fin n → ℝ} (hv₀ : v₀ ∈ S) {z : Fin n → ℝ} (hz : ∑ k : Fin n, v₀ k * z k ≠ 0)
    {w : Fin (ri - 1) → (Fin n → ℝ)} (hwS : ∀ l, w l ∈ S)
    (hwz : ∀ l, ∑ k : Fin n, w l k * z k = 0)
    {τ : Fin (ri - 1) → Fin n} (hwτ : ∀ l₀ l₁, w l₀ (τ l₁) = if l₀ = l₁ then 1 else 0) :
    ∀ v ∈ S, ∃ c : Fin ri → ℝ,
      v = ∑ l : Fin ri, c l • (if h : l.1 = 0 then v₀ else w ⟨l.1 - 1, by omega⟩) := by
  let Bv : Fin ri → (Fin n → ℝ) := fun l ↦ if h : l.1 = 0 then v₀ else w ⟨l.1 - 1, by omega⟩
  have hli : LinearIndependent ℝ Bv := by
    rw [Fintype.linearIndependent_iff]; intro c hc l
    have hexp : ∑ j : Fin ri, c j * (∑ k : Fin n, Bv j k * z k) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simpa [Finset.sum_mul, smul_eq_mul] using congrArg (· * z k) (congrFun hc k)
    have hc0 : c ⟨0, hri⟩ = 0 := (mul_eq_zero.mp (by
      rw [← hexp]; symm
      refine (Finset.sum_eq_single (⟨0, hri⟩ : Fin ri) (fun j _ hj ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [Bv])
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      simp [Bv, hj0, hwz])).resolve_right hz
    by_cases hl0 : l.1 = 0
    · exact (Fin.ext hl0 : l = ⟨0, hri⟩) ▸ hc0
    · let l₁ : Fin (ri - 1) := ⟨l.1 - 1, by omega⟩
      have heval := congrFun hc (τ l₁)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      have hterm : ∑ j : Fin ri, c j * Bv j (τ l₁) = c l := by
        refine (Finset.sum_eq_single l (fun j _ hj ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [Bv, hl0, hwτ l₁ l₁, l₁])
        by_cases hj0 : j.1 = 0
        · rw [(Fin.ext hj0 : j = ⟨0, hri⟩), hc0, zero_mul]
        · simp [Bv, hj0, hwτ _ l₁, show (⟨j.1 - 1, by omega⟩ : Fin (ri - 1)) ≠ l₁ from
            fun h ↦ hj (Fin.ext (by have := congrArg Fin.val h; dsimp [l₁] at this; omega))]
      rwa [hterm] at heval
  have hspan : Submodule.span ℝ (Set.range Bv) = S := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr fun _ ⟨l, hl⟩ ↦ hl ▸ by dsimp only [Bv]; split_ifs; exacts [hv₀, hwS _])
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, hS])
  intro v hv
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp (hspan.symm ▸ hv) with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

private lemma exists_rref_coords_from_subspace {n ri : ℕ} {ι : Type*} [Finite ι] (hri : 0 < ri)
    (S V : Submodule ℝ (Fin n → ℝ)) (hS : Module.finrank ℝ S = ri)
    (hV : Module.finrank ℝ V = ri - 1) (hVS : V ≤ S) {v₀ : Fin n → ℝ} (hv₀ : v₀ ∈ S)
    {z : Fin n → ℝ} (hz : ∑ k : Fin n, v₀ k * z k ≠ 0) (hVz : ∀ v ∈ V, ∑ k : Fin n, v k * z k = 0)
    (res : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)) (hdisj : Disjoint V (LinearMap.ker res))
    (τ : ι → Fin n) (hres_τ : ∀ (v : Fin n → ℝ) (s : ι), res v s = v (τ s))
    (rows : Fin ri → Fin n → ℝ) (hrows : ∀ j, rows j ∈ S) :
    ∃ (σ : Fin (ri - 1) ↪ ι) (u : Fin (ri - 1) → ι → ℝ) (w : Fin (ri - 1) → Fin n → ℝ)
      (M : Fin ri → Fin ri → ℝ), (∀ l₀ l₁, u l₀ (σ l₁) = if l₀ = l₁ then 1 else 0) ∧
      (∀ l₀, w l₀ ∈ V ∧ res (w l₀) = u l₀) ∧
      (∀ j, rows j = ∑ l : Fin ri,
        M j l • (if h : l.1 = 0 then v₀ else w ⟨l.1 - 1, by omega⟩)) := by
  obtain ⟨σ, u, hu_mem, -, hu_kr⟩ := exists_rref_basis (V.map res)
    (by rw [finrank_map_eq_of_disjoint res V hdisj, hV])
  choose w hwV hw_res using fun l₀ : Fin (ri - 1) ↦ hu_mem l₀
  have hw_tau : ∀ l₀ l₁, w l₀ (τ (σ l₁)) = if l₀ = l₁ then 1 else 0 := fun l₀ l₁ ↦ by
    rw [← hres_τ (w l₀) (σ l₁), hw_res l₀, hu_kr]
  choose M hM using fun j : Fin ri ↦ exists_coords_of_dot_ortho_and_rref hri S hS hv₀ hz
    (fun l₀ ↦ hVS (hwV l₀)) (fun l₀ ↦ hVz (w l₀) (hwV l₀)) hw_tau (rows j) (hrows j)
  exact ⟨σ, u, w, M, hu_kr, fun l₀ ↦ ⟨hwV l₀, hw_res l₀⟩, hM⟩

private lemma sum_eq_add_sum_ne {n : ℕ} (a : Fin n) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f a + ∑ t : {t : Fin n // t ≠ a}, f t.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1; exact Finset.sum_subtype (Finset.univ.erase a) (fun _ ↦ by simp) f

private lemma sum_eq_add_add_sum_ne_ne {n : ℕ} {a q₂ : Fin n} (hq : q₂ ≠ a) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f a + f q₂ + ∑ t : {t : Fin n // t ≠ a ∧ t ≠ q₂}, f t.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q₂⟩),
    ← add_assoc]
  congr 1
  exact Finset.sum_subtype ((Finset.univ.erase a).erase q₂)
    (fun _ ↦ by simp [Finset.mem_erase, and_comm]) f

private lemma cramer_two_eq {x₁ x₂ p₁ p₂ s₁ s₂ : ℝ} (v₁ v₂ : ℝ) (hdet : x₁ * p₂ - x₂ * p₁ ≠ 0)
    (h1 : v₁ * x₁ + v₂ * x₂ + s₁ = 0) (h2 : v₁ * p₁ + v₂ * p₂ + s₂ = 0) :
    v₁ = (- s₁ * p₂ + s₂ * x₂) / (x₁ * p₂ - x₂ * p₁) ∧
      v₂ = (- x₁ * s₂ + p₁ * s₁) / (x₁ * p₂ - x₂ * p₁) := by
  constructor <;> rw [eq_div_iff hdet]
  · linear_combination p₂ * h1 - x₂ * h2
  · linear_combination -p₁ * h1 + x₁ * h2

/-! ### Sard parametrization, differentiability, and covering -/

private inductive BlockChoice (n : ℕ) (a b : Fin n) (ri : ℕ) : Type
  | orth : BlockChoice n a b ri
  | contains (σ : Fin (ri - 1) ↪ {k : Fin n // k ≠ a}) : BlockChoice n a b ri
  | oblique (j₁ : {k : Fin n // k ≠ b}) (q₂ : {k : Fin n // k ≠ a})
      (σ : Fin (ri - 1) ↪ {k : Fin n // k ≠ a ∧ k ≠ q₂.1}) : BlockChoice n a b ri

private instance instFiniteBlockChoice (n : ℕ) (a b : Fin n) (ri : ℕ) :
    Finite (BlockChoice n a b ri) := by
  let f : BlockChoice n a b ri → Option (Fin (ri - 1) → Fin n) ⊕
      ({k : Fin n // k ≠ b} × {k : Fin n // k ≠ a} × (Fin (ri - 1) → Fin n))
    | .orth => Sum.inl none | .contains σ => Sum.inl (some fun l ↦ (σ l).1)
    | .oblique j₁ q₂ σ => Sum.inr (j₁, q₂, fun l ↦ (σ l).1)
  refine Finite.of_injective f fun x y hxy ↦ ?_
  cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq] at hxy
  · rfl
  · exact congrArg BlockChoice.contains (DFunLike.ext _ _ fun l ↦ Subtype.ext (congrFun hxy l))
  · rcases hxy with ⟨rfl, rfl, hσ⟩
    exact congrArg (BlockChoice.oblique _ _)
      (Function.Embedding.ext fun l ↦ Subtype.ext (congrFun hσ l))

private abbrev Config (n : ℕ) (r : Fin (2 * n - 1) → ℕ) : Type :=
  Σ (a b : Fin n), ∀ i : Fin (2 * n - 1), BlockChoice n a b (r i)

private def BlockParamIdx (n : ℕ) (a b : Fin n) (ri : ℕ) : BlockChoice n a b ri → Type
  | .orth => Fin ri × {k : Fin n // k ≠ a}
  | .contains σ => (Fin ri × Fin ri) ⊕
      (Fin (ri - 1) × {k : {k : Fin n // k ≠ a} // k ∉ Finset.univ.image σ})
  | .oblique j₁ q₂ σ => {k : {k : Fin n // k ≠ b} // k ≠ j₁} ⊕ ((Fin (ri - 1) ×
      {k : {k : Fin n // k ≠ a ∧ k ≠ q₂.1} // k ∉ Finset.univ.image σ}) ⊕ (Fin ri × Fin ri))

private instance instFintypeBlockParamIdx (n : ℕ) (a b : Fin n) (ri : ℕ)
    (ch : BlockChoice n a b ri) : Fintype (BlockParamIdx n a b ri ch) := by
  cases ch <;> dsimp [BlockParamIdx] <;> infer_instance

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card {y : α // y ≠ x} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma card_subtype_not_mem_image {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (σ : α ↪ β) : Fintype.card {y : β // y ∉ Finset.univ.image σ} =
      Fintype.card β - Fintype.card α := by
  rw [Fintype.card_subtype_compl]; congr 1
  rw [Fintype.card_coe, Finset.card_image_of_injective _ σ.injective, Finset.card_univ]

private lemma card_blockParamIdx_le {n : ℕ} (hn : 2 ≤ n) (a b : Fin n)
    {ri : ℕ} (hri_pos : 0 < ri) (hri_lt : ri < n) (ch : BlockChoice n a b ri) :
    Fintype.card (BlockParamIdx n a b ri ch) ≤ ri * n - 1 := by
  cases ch with
  | orth =>
    dsimp [BlockParamIdx]
    rw [Fintype.card_prod, Fintype.card_fin, card_subtype_ne, Fintype.card_fin,
      Nat.mul_sub_left_distrib, mul_one]; omega
  | contains σ =>
    dsimp [BlockParamIdx]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_subtype_not_mem_image,
      card_subtype_ne]; simp only [Fintype.card_fin]
    rw [show n - 1 - (ri - 1) = n - ri by omega]
    zify [hri_pos, hri_lt.le, show 1 ≤ ri * n by nlinarith]; nlinarith
  | oblique j₁ q₂ σ =>
    dsimp [BlockParamIdx]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      card_subtype_ne, card_subtype_ne, card_subtype_not_mem_image]; simp only [Fintype.card_fin]
    have hcard2 : Fintype.card {k : Fin n // k ≠ a ∧ k ≠ q₂.1} = n - 2 := by
      rw [Fintype.card_congr (show {k : Fin n // k ≠ a ∧ k ≠ q₂.1} ≃
        {k : {k : Fin n // k ≠ a} // k ≠ q₂} from
        ⟨fun k ↦ ⟨⟨k.1, k.2.1⟩, fun h ↦ k.2.2 (congrArg Subtype.val h)⟩,
         fun k ↦ ⟨k.1.1, k.1.2, fun h ↦ k.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩),
        card_subtype_ne, card_subtype_ne, Fintype.card_fin]; omega
    rw [hcard2, show n - 1 - 1 = n - 2 by omega, show n - 2 - (ri - 1) = n - ri - 1 by omega]
    zify [hn, hri_pos, hri_lt.le, show 1 ≤ n - ri by omega, show 1 ≤ ri * n by nlinarith]; nlinarith

private abbrev ParamIdx (n : ℕ) (r : Fin (2 * n - 1) → ℕ) (c : Config n r) : Type :=
  {k : Fin n // k ≠ c.1} ⊕ {k : Fin n // k ≠ c.2.1} ⊕
    (Σ i : Fin (2 * n - 1), BlockParamIdx n c.1 c.2.1 (r i) (c.2.2 i))

private abbrev ParamVec (n : ℕ) (r : Fin (2 * n - 1) → ℕ) (c : Config n r) : Type :=
  ParamIdx n r c → ℝ

private abbrev Ambient (n : ℕ) (r : Fin (2 * n - 1) → ℕ) : Type :=
  (Σ i : Fin (2 * n - 1), Fin (r i) × Fin n) → ℝ

private lemma finrank_paramVec_lt_ambient {n : ℕ} (hn : 2 ≤ n)
    (r : Fin (2 * n - 1) → ℕ) (hr : ∀ i, 0 < r i ∧ r i < n) (c : Config n r) :
    Module.finrank ℝ (ParamVec n r c) < Module.finrank ℝ (Ambient n r) := by
  rw [Module.finrank_pi, Module.finrank_pi]; dsimp only [ParamIdx]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma,
    card_subtype_ne, card_subtype_ne, Fintype.card_fin]
  have hsum_le : ∑ i : Fin (2 * n - 1), Fintype.card (BlockParamIdx n c.1 c.2.1 (r i) (c.2.2 i)) ≤
      ∑ i : Fin (2 * n - 1), (r i * n - 1) :=
    Finset.sum_le_sum fun i _ ↦ card_blockParamIdx_le hn c.1 c.2.1 (hr i).1 (hr i).2 (c.2.2 i)
  have hsum_eq : ∑ i : Fin (2 * n - 1), (r i * n - 1) + (2 * n - 1) =
      ∑ i : Fin (2 * n - 1), r i * n := by
    trans ∑ i : Fin (2 * n - 1), ((r i * n - 1) + 1)
    · rw [Finset.sum_add_distrib]; simp
    · exact Finset.sum_congr rfl fun i _ ↦ by
        have hpos : 1 ≤ r i * n := Nat.mul_pos (hr i).1 (by omega); omega
  have hamb : ∑ i : Fin (2 * n - 1), Fintype.card (Fin (r i) × Fin n) =
      ∑ i : Fin (2 * n - 1), r i * n := Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hamb]; omega

private noncomputable def rrefCoord {α : Type*} [DecidableEq α] {k : ℕ} (σ : Fin k ↪ α)
    (uFree : Fin k → {s : α // s ∉ Finset.univ.image σ} → ℝ) (l₀ : Fin k) (s : α) : ℝ :=
  if hs : s ∈ Finset.univ.image σ then (if s = σ l₀ then 1 else 0) else uFree l₀ ⟨s, hs⟩

private lemma rrefCoord_eq {α : Type*} [DecidableEq α] {k : ℕ} (σ : Fin k ↪ α)
    (u : Fin k → α → ℝ) (hu : ∀ l₀ l₁, u l₀ (σ l₁) = if l₀ = l₁ then 1 else 0)
    (l₀ : Fin k) (s : α) : rrefCoord σ (fun j t ↦ u j t.1) l₀ s = u l₀ s := by
  dsimp only [rrefCoord]; by_cases hs : s ∈ Finset.univ.image σ
  · rw [dite_eq_left hs]; rcases Finset.mem_image.mp hs with ⟨l₁, _, rfl⟩
    simp only [σ.injective.eq_iff, hu l₀ l₁, eq_comm]
  · rw [dite_eq_right hs]

private noncomputable def xVec {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (c : Config n r)
    (θ : ParamVec n r c) (k : Fin n) : ℝ :=
  if h : k = c.1 then 1 else θ (Sum.inl ⟨k, h⟩)

private noncomputable def yVec {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (c : Config n r)
    (θ : ParamVec n r c) (k : Fin n) : ℝ :=
  if h : k = c.2.1 then 1 else θ (Sum.inr (Sum.inl ⟨k, h⟩))

private noncomputable def pVecAux {n : ℕ} (b : Fin n) (j₁ : {k : Fin n // k ≠ b})
    (pFree : {k : {k : Fin n // k ≠ b} // k ≠ j₁} → ℝ) (yV : Fin n → ℝ) (k : Fin n) : ℝ :=
  let pRest : {t : Fin n // t ≠ b} → ℝ := fun t ↦ if ht : t = j₁ then 1 else pFree ⟨t, ht⟩
  if h1 : k = j₁.1 then 1
  else if hb : k = b then - ∑ t : {t : Fin n // t ≠ b}, pRest t * yV t.1
  else pFree ⟨⟨k, hb⟩, fun heq ↦ h1 (congrArg Subtype.val heq)⟩

private noncomputable def obliqueW {n ri : ℕ} (a : Fin n) (q₂ : {k : Fin n // k ≠ a})
    (σ : Fin (ri - 1) ↪ {k : Fin n // k ≠ a ∧ k ≠ q₂.1})
    (uFree : Fin (ri - 1) →
      {t : {k : Fin n // k ≠ a ∧ k ≠ q₂.1} // t ∉ Finset.univ.image σ} → ℝ)
    (xV p : Fin n → ℝ) (l₀ : Fin (ri - 1)) (t : Fin n) : ℝ :=
  let u := rrefCoord σ uFree l₀
  let s₁ := ∑ s : {s : Fin n // s ≠ a ∧ s ≠ q₂.1}, u s * xV s.1
  let s₂ := ∑ s : {s : Fin n // s ≠ a ∧ s ≠ q₂.1}, u s * p s.1
  let det2 := xV a * p q₂.1 - xV q₂.1 * p a
  if ht1 : t = a then (- s₁ * p q₂.1 + s₂ * xV q₂.1) / det2
  else if ht2 : t = q₂.1 then (- xV a * s₂ + p a * s₁) / det2
  else u ⟨t, ht1, ht2⟩

private noncomputable def det2Aux {n : ℕ} (a b : Fin n) (ri : ℕ) :
    (ch : BlockChoice n a b ri) → (BlockParamIdx n a b ri ch → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | .orth, _, _, _ => 1
  | .contains _, _, _, _ => 1
  | .oblique j₁ q₂ _, par, xV, yV =>
      let p := pVecAux b j₁ (fun t ↦ par (Sum.inl t)) yV
      xV a * p q₂.1 - xV q₂.1 * p a

private noncomputable def blockVecAux {n : ℕ} (a b : Fin n) (ri : ℕ) :
    (ch : BlockChoice n a b ri) → (BlockParamIdx n a b ri ch → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) → Fin ri → Fin n → ℝ
  | .orth, par, xV, _, j, k =>
      if hk : k = a then - ∑ t : {t : Fin n // t ≠ a}, par (j, t) * xV t.1 else par (j, ⟨k, hk⟩)
  | .contains σ, par, xV, _, j, k =>
      let u := rrefCoord σ (fun l₀ t ↦ par (Sum.inr (l₀, t)))
      let w : Fin (ri - 1) → Fin n → ℝ := fun l₀ t ↦
        if ht : t = a then - ∑ s : {s : Fin n // s ≠ a}, u l₀ s * xV s.1 else u l₀ ⟨t, ht⟩
      ∑ l : Fin ri, par (Sum.inl (j, l)) * (if hl : l.1 = 0 then xV k else w ⟨l.1 - 1, by omega⟩ k)
  | .oblique j₁ q₂ σ, par, xV, yV, j, k =>
      let p := pVecAux b j₁ (fun t ↦ par (Sum.inl t)) yV
      let w := obliqueW a q₂ σ (fun l₀ t ↦ par (Sum.inr (Sum.inl (l₀, t)))) xV p
      ∑ l : Fin ri, par (Sum.inr (Sum.inr (j, l))) *
        (if hl : l.1 = 0 then p k else w ⟨l.1 - 1, by omega⟩ k)

private noncomputable def paramMap {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (c : Config n r)
    (θ : ParamVec n r c) : Ambient n r :=
  fun q ↦ blockVecAux c.1 c.2.1 (r q.1) (c.2.2 q.1)
    (fun s ↦ θ (Sum.inr (Sum.inr ⟨q.1, s⟩))) (xVec c θ) (yVec c θ) q.2.1 q.2.2

private def openDom {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (c : Config n r) : Set (ParamVec n r c) :=
  {θ | ∀ i : Fin (2 * n - 1), det2Aux c.1 c.2.1 (r i) (c.2.2 i)
    (fun s ↦ θ (Sum.inr (Sum.inr ⟨i, s⟩))) (xVec c θ) (yVec c θ) ≠ 0}

private lemma differentiableAt_rrefCoord {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq α] {k : ℕ} (σ : Fin k ↪ α)
    (uFree : E → Fin k → {s : α // s ∉ Finset.univ.image σ} → ℝ)
    (θ : E) (hu : ∀ l₀ s, DifferentiableAt ℝ (fun t ↦ uFree t l₀ s) θ) (l₀ : Fin k) (s : α) :
    DifferentiableAt ℝ (fun t ↦ rrefCoord σ (uFree t) l₀ s) θ := by
  dsimp only [rrefCoord]; split_ifs
  exacts [differentiableAt_const _, differentiableAt_const _, hu _ _]

private lemma differentiableAt_pVecAux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (b : Fin n) (j₁ : {k : Fin n // k ≠ b})
    (pFree : E → {k : {k : Fin n // k ≠ b} // k ≠ j₁} → ℝ) (yV : E → Fin n → ℝ) (θ : E)
    (hp : ∀ s, DifferentiableAt ℝ (fun t ↦ pFree t s) θ)
    (hy : ∀ k, DifferentiableAt ℝ (fun t ↦ yV t k) θ) (k : Fin n) :
    DifferentiableAt ℝ (fun t ↦ pVecAux b j₁ (pFree t) (yV t) k) θ := by
  dsimp only [pVecAux]; split_ifs
  · exact differentiableAt_const 1
  · exact DifferentiableAt.fun_neg (DifferentiableAt.fun_sum fun s _ ↦
      DifferentiableAt.fun_mul (by split_ifs; exacts [differentiableAt_const 1, hp _]) (hy s.1))
  · exact hp _

private lemma differentiableAt_obliqueW {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n ri : ℕ} (a : Fin n) (q₂ : {k : Fin n // k ≠ a})
    (σ : Fin (ri - 1) ↪ {k : Fin n // k ≠ a ∧ k ≠ q₂.1})
    (uFree : E → Fin (ri - 1) →
      {t : {k : Fin n // k ≠ a ∧ k ≠ q₂.1} // t ∉ Finset.univ.image σ} → ℝ)
    (xV p : E → Fin n → ℝ) (θ : E) (hu : ∀ l₀ s, DifferentiableAt ℝ (fun t ↦ uFree t l₀ s) θ)
    (hx : ∀ k, DifferentiableAt ℝ (fun t ↦ xV t k) θ)
    (hp : ∀ k, DifferentiableAt ℝ (fun t ↦ p t k) θ)
    (hdet : xV θ a * p θ q₂.1 - xV θ q₂.1 * p θ a ≠ 0) (l₀ : Fin (ri - 1)) (k : Fin n) :
    DifferentiableAt ℝ (fun t ↦ obliqueW a q₂ σ (uFree t) (xV t) (p t) l₀ k) θ := by
  have hs : ∀ f : E → Fin n → ℝ, (∀ s, DifferentiableAt ℝ (fun t ↦ f t s) θ) →
      DifferentiableAt ℝ (fun t ↦ ∑ s : {s : Fin n // s ≠ a ∧ s ≠ q₂.1},
        rrefCoord σ (uFree t) l₀ s * f t s.1) θ := fun f hf ↦
    DifferentiableAt.fun_sum fun s _ ↦
      (differentiableAt_rrefCoord σ uFree θ hu l₀ s).fun_mul (hf s.1)
  have hdiv : ∀ {f : E → ℝ}, DifferentiableAt ℝ f θ →
      DifferentiableAt ℝ (fun t ↦ f t / (xV t a * p t q₂.1 - xV t q₂.1 * p t a)) θ := fun hf ↦ by
    simpa [div_eq_mul_inv] using hf.fun_mul
      ((((hx a).fun_mul (hp q₂.1)).fun_sub ((hx q₂.1).fun_mul (hp a))).fun_inv hdet)
  dsimp only [obliqueW]; by_cases ht1 : k = a
  · simp only [dite_eq_left ht1]
    exact hdiv (((hs xV hx).fun_neg.fun_mul (hp q₂.1)).fun_add ((hs p hp).fun_mul (hx q₂.1)))
  · simp only [dite_eq_right ht1]; by_cases ht2 : k = q₂.1
    · simp only [dite_eq_left ht2]
      exact hdiv (((hx a).fun_neg.fun_mul (hs p hp)).fun_add ((hp a).fun_mul (hs xV hx)))
    · simp only [dite_eq_right ht2]; exact differentiableAt_rrefCoord σ uFree θ hu l₀ ⟨k, ht1, ht2⟩

private lemma differentiableAt_blockVecAux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a b : Fin n) (ri : ℕ) (ch : BlockChoice n a b ri)
    (par : E → BlockParamIdx n a b ri ch → ℝ) (xV yV : E → Fin n → ℝ) (θ : E)
    (hpar : ∀ s, DifferentiableAt ℝ (fun t ↦ par t s) θ)
    (hx : ∀ k, DifferentiableAt ℝ (fun t ↦ xV t k) θ)
    (hy : ∀ k, DifferentiableAt ℝ (fun t ↦ yV t k) θ)
    (hdet : det2Aux a b ri ch (par θ) (xV θ) (yV θ) ≠ 0) (j : Fin ri) (k : Fin n) :
    DifferentiableAt ℝ (fun t ↦ blockVecAux a b ri ch (par t) (xV t) (yV t) j k) θ := by
  cases ch with
  | orth =>
    dsimp only [blockVecAux]; split_ifs
    · exact DifferentiableAt.fun_neg (DifferentiableAt.fun_sum fun s _ ↦ (hpar _).fun_mul (hx s.1))
    · exact hpar _
  | contains σ =>
    dsimp only [blockVecAux]
    refine DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_mul (hpar _) ?_
    by_cases hl : l.1 = 0
    · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_left hl]; exact hx k
    · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_right hl]
      by_cases hk : k = a
      · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_left hk]
        exact DifferentiableAt.fun_neg (DifferentiableAt.fun_sum fun s _ ↦
          (differentiableAt_rrefCoord σ _ θ (fun _ _ ↦ hpar _) _ s).fun_mul (hx s.1))
      · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_right hk]
        exact differentiableAt_rrefCoord σ _ θ (fun _ _ ↦ hpar _) _ ⟨k, hk⟩
  | oblique j₁ q₂ σ =>
    have hp_diff : ∀ s : Fin n,
        DifferentiableAt ℝ (fun t ↦ pVecAux b j₁ (fun u ↦ par t (Sum.inl u)) (yV t) s) θ :=
      fun s ↦ differentiableAt_pVecAux b j₁ _ yV θ (fun _ ↦ hpar _) hy s
    dsimp only [blockVecAux]
    refine DifferentiableAt.fun_sum fun l _ ↦ DifferentiableAt.fun_mul (hpar _) ?_
    by_cases hl : l.1 = 0
    · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_left hl]; exact hp_diff k
    · rw [show (fun t ↦ _) = _ from funext fun _ ↦ dite_eq_right hl]
      exact differentiableAt_obliqueW a q₂ σ _ xV _ θ (fun _ _ ↦ hpar _) hx hp_diff hdet _ k

private lemma differentiableOn_paramMap {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (c : Config n r) :
    DifferentiableOn ℝ (paramMap c) (openDom c) := fun θ hθ ↦
  differentiableWithinAt_pi.mpr fun q ↦ by
    change DifferentiableWithinAt ℝ (fun t ↦ blockVecAux c.1 c.2.1 (r q.1) (c.2.2 q.1)
      (fun s ↦ t (Sum.inr (Sum.inr ⟨q.1, s⟩))) (xVec c t) (yVec c t) q.2.1 q.2.2) (openDom c) θ
    exact (differentiableAt_blockVecAux c.1 c.2.1 (r q.1) (c.2.2 q.1)
      (fun t s ↦ t (Sum.inr (Sum.inr ⟨q.1, s⟩))) (xVec c) (yVec c) θ
      (fun _ ↦ differentiableAt_apply _ θ)
      (fun _ ↦ by dsimp [xVec]; split_ifs; exacts [differentiableAt_const 1,
        differentiableAt_apply _ θ])
      (fun _ ↦ by dsimp [yVec]; split_ifs; exacts [differentiableAt_const 1,
        differentiableAt_apply _ θ])
      (hθ q.1) q.2.1 q.2.2).differentiableWithinAt

private noncomputable def rowVec {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (A : Ambient n r)
    (i : Fin (2 * n - 1)) (j : Fin (r i)) (k : Fin n) : ℝ := A ⟨i, (j, k)⟩

private noncomputable def subspaceFam {n : ℕ} {r : Fin (2 * n - 1) → ℕ} (A : Ambient n r)
    (i : Fin (2 * n - 1)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin (r i) ↦ WithLp.toLp 2 (rowVec A i j))

private lemma inner_toLp_eq_sum {n : ℕ} (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = ∑ k : Fin n, u k * v k := by
  simp [PiLp.inner_apply, mul_comm]

private lemma mem_span_rows_iff {n ri : ℕ} (rows : Fin ri → Fin n → ℝ) (v : Fin n → ℝ) :
    v ∈ Submodule.span ℝ (Set.range rows) ↔
      WithLp.toLp 2 v ∈ Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j)) := by
  let eLp : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  rw [show Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j)) =
    (Submodule.span ℝ (Set.range rows)).map eLp.toLinearMap by
      rw [Submodule.map_span, ← Set.range_comp]; rfl]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ (eLp.injective heq) ▸ hw⟩

private lemma exists_blockChoice_contains {n ri : ℕ} (hri : 0 < ri)
    {a b : Fin n} {x y : EuclideanSpace ℝ (Fin n)} (hxa : x.ofLp a = 1)
    {rows : Fin ri → Fin n → ℝ} (hS_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) = ri)
    (hxS : x.ofLp ∈ Submodule.span ℝ (Set.range rows)) :
    ∃ (ch : BlockChoice n a b ri) (par : BlockParamIdx n a b ri ch → ℝ),
      det2Aux a b ri ch par x.ofLp y.ofLp ≠ 0 ∧ blockVecAux a b ri ch par x.ofLp y.ofLp = rows := by
  classical
  let S := Submodule.span ℝ (Set.range rows); let xF := x.ofLp
  have hx_dot_pos : ∑ k : Fin n, xF k * xF k ≠ 0 := by
    have h1 := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (xF k)) (Finset.mem_univ a)
    rw [show xF a = 1 from hxa, mul_one] at h1; linarith
  obtain ⟨V, hV_dim, hVS, hVx⟩ := finrank_ortho_subspace S hS_dim hxS hx_dot_pos
  let res₁ : (Fin n → ℝ) →ₗ[ℝ] ({t : Fin n // t ≠ a} → ℝ) :=
    { toFun := fun v t ↦ v t.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hV_disj : Disjoint V (LinearMap.ker res₁) := by
    rw [disjoint_iff, eq_bot_iff]; intro v ⟨hvV, hvker⟩
    have hv0 : ∀ t : Fin n, t ≠ a → v t = 0 := fun t ht ↦ congrFun hvker ⟨t, ht⟩
    have hdot := hVx v hvV
    rw [sum_eq_add_sum_ne a (fun k ↦ v k * xF k), show xF a = 1 from hxa, mul_one,
      Finset.sum_eq_zero fun t _ ↦ by rw [hv0 t.1 t.2, zero_mul], add_zero] at hdot
    exact (Submodule.mem_bot ℝ).mpr (funext fun k ↦ if hk : k = a then hk ▸ hdot else hv0 k hk)
  obtain ⟨σ, u, w, M, hu_kr, hw_prop, hM⟩ := exists_rref_coords_from_subspace hri S V hS_dim
    hV_dim hVS hxS hx_dot_pos hVx res₁ hV_disj Subtype.val (fun _ _ ↦ rfl) rows
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩)
  let par : BlockParamIdx n a b ri (.contains σ) → ℝ := fun
    | .inl (j, l) => M j l | .inr (l₀, t) => u l₀ t.1
  refine ⟨.contains σ, par, one_ne_zero, funext fun j ↦ funext fun k ↦ ?_⟩
  have hbv_eq : blockVecAux a b ri (.contains σ) par xF y.ofLp j k =
      (∑ l : Fin ri, M j l • (if h : l.1 = 0 then xF else w ⟨l.1 - 1, by omega⟩)) k := by
    dsimp only [blockVecAux]; rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, par]; congr 1
    by_cases hl : l.1 = 0
    · rw [dite_eq_left hl, dite_eq_left hl]
    · rw [dite_eq_right hl, dite_eq_right hl]; simp only [rrefCoord_eq σ u hu_kr]
      let l₀ : Fin (ri - 1) := ⟨l.1 - 1, by omega⟩
      by_cases ht : k = a
      · rw [dite_eq_left ht, ht]
        have hdot := hVx (w l₀) (hw_prop l₀).1
        rw [sum_eq_add_sum_ne a (fun s ↦ w l₀ s * xF s), show xF a = 1 from hxa, mul_one] at hdot
        have hsum_eq : ∑ s : {s : Fin n // s ≠ a}, u l₀ s * xF s.1 =
            ∑ s : {s : Fin n // s ≠ a}, w l₀ s.1 * xF s.1 :=
          Finset.sum_congr rfl fun s _ ↦ by rw [← congrFun (hw_prop l₀).2 s]; rfl
        rw [hsum_eq]; linarith
      · rw [dite_eq_right ht]; exact (congrFun (hw_prop l₀).2 ⟨k, ht⟩).symm
  rw [hbv_eq, ← hM j]

private lemma exists_blockChoice_oblique {n ri : ℕ} (hri : 0 < ri)
    {a b : Fin n} {x y : EuclideanSpace ℝ (Fin n)} (hxa : x.ofLp a = 1) (hyb : y.ofLp b = 1)
    {rows : Fin ri → Fin n → ℝ} (hS_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) = ri)
    (hxW : x ∉ Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j)))
    (hp0 : (Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j))).starProjection x ≠ 0)
    (horth : ⟪(Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j))).starProjection x,
      y⟫_ℝ = 0) :
    ∃ (ch : BlockChoice n a b ri) (par : BlockParamIdx n a b ri ch → ℝ),
      det2Aux a b ri ch par x.ofLp y.ofLp ≠ 0 ∧ blockVecAux a b ri ch par x.ofLp y.ofLp = rows := by
  classical
  let W := Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j))
  let S := Submodule.span ℝ (Set.range rows)
  let xF := x.ofLp; let yF := y.ofLp; let p := W.starProjection x; let pF := p.ofLp
  have hpy_dot : ∑ k : Fin n, pF k * yF k = 0 := by
    change ⟪p, y⟫_ℝ = 0 at horth
    rwa [show p = WithLp.toLp 2 pF from rfl, show y = WithLp.toLp 2 yF from rfl,
      inner_toLp_eq_sum] at horth
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : {k : Fin n // k ≠ b}, pF j₁.1 ≠ 0 := by
    by_contra h; push Not at h
    rw [sum_eq_add_sum_ne b (fun k ↦ pF k * yF k),
      Finset.sum_eq_zero fun t _ ↦ by rw [h t, zero_mul], add_zero,
      show yF b = 1 from hyb, mul_one] at hpy_dot
    exact hp0 (PiLp.ext fun k ↦ if hk : k = b then hk ▸ hpy_dot else h ⟨k, hk⟩)
  let p' : Fin n → ℝ := (pF j₁.1)⁻¹ • pF
  have hp'S : p' ∈ S :=
    S.smul_mem _ ((mem_span_rows_iff rows pF).mpr (W.orthogonalProjectionOnto x).2)
  have hp'j₁ : p' j₁.1 = 1 := by simp [p', inv_mul_cancel₀ hj₁]
  obtain ⟨q₂, hdet2⟩ : ∃ q₂ : {k : Fin n // k ≠ a}, xF a * p' q₂.1 - xF q₂.1 * p' a ≠ 0 := by
    by_contra h; push Not at h
    have hp'_eq : p' = p' a • xF := funext fun k ↦ if hk : k = a then by
      rw [hk]; simp only [Pi.smul_apply, smul_eq_mul, show xF a = 1 from hxa, mul_one] else by
      have hk0 := h ⟨k, hk⟩; rw [show xF a = 1 from hxa, one_mul, sub_eq_zero] at hk0
      simpa [smul_eq_mul, mul_comm] using hk0
    have hp'a : p' a ≠ 0 := fun h0 ↦ by have := congrFun hp'_eq j₁.1; simp [h0, hp'j₁] at this
    exact hxW ((mem_span_rows_iff rows xF).mp (by
      rw [show xF = (p' a)⁻¹ • p' from funext fun k ↦ by
        simp [congrFun hp'_eq k, smul_eq_mul, inv_mul_cancel_left₀ hp'a]]
      exact S.smul_mem _ hp'S))
  have hp'_dot_pos : ∑ k : Fin n, p' k * p' k ≠ 0 := by
    have h1 := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (p' k)) (Finset.mem_univ j₁.1)
    rw [hp'j₁, mul_one] at h1; linarith
  obtain ⟨W₀, hW₀_dim, hW₀S, hW₀p'⟩ := finrank_ortho_subspace S hS_dim hp'S hp'_dot_pos
  have hW₀x : ∀ v ∈ W₀, ∑ k : Fin n, v k * xF k = 0 := fun v hv ↦ by
    have hvp : ⟪WithLp.toLp 2 v, p⟫_ℝ = 0 := by
      rw [show p = (pF j₁.1) • WithLp.toLp 2 p' from by
        ext k; simp [p', pF, smul_eq_mul, mul_inv_cancel_left₀ hj₁],
        inner_smul_right, inner_toLp_eq_sum, hW₀p' v hv, mul_zero]
    have hvxp := (Submodule.mem_orthogonal W (x - p)).mp
      (Submodule.sub_starProjection_mem_orthogonal x) _ ((mem_span_rows_iff rows v).mp (hW₀S hv))
    rw [inner_sub_right, hvp, sub_zero] at hvxp
    rwa [show x = WithLp.toLp 2 xF from rfl, inner_toLp_eq_sum] at hvxp
  let res₂ : (Fin n → ℝ) →ₗ[ℝ] ({t : Fin n // t ≠ a ∧ t ≠ q₂.1} → ℝ) :=
    { toFun := fun v t ↦ v t.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hW₀_disj : Disjoint W₀ (LinearMap.ker res₂) := by
    rw [disjoint_iff, eq_bot_iff]; intro v ⟨hvW₀, hvker⟩
    have hs0 : ∀ f : Fin n → ℝ, ∑ t : {t : Fin n // t ≠ a ∧ t ≠ q₂.1}, v t.1 * f t.1 = 0 :=
      fun f ↦ Finset.sum_eq_zero fun t _ ↦ by rw [show v t.1 = 0 from congrFun hvker t, zero_mul]
    have hvx := hW₀x v hvW₀; have hvp' := hW₀p' v hvW₀
    rw [sum_eq_add_add_sum_ne_ne q₂.2 (fun k ↦ v k * xF k), hs0] at hvx
    rw [sum_eq_add_add_sum_ne_ne q₂.2 (fun k ↦ v k * p' k), hs0] at hvp'
    have hcr := cramer_two_eq (v a) (v q₂.1) hdet2 hvx hvp'
    exact (Submodule.mem_bot ℝ).mpr (funext fun k ↦ if hk1 : k = a then hk1 ▸ by simpa using hcr.1
      else if hk2 : k = q₂.1 then hk2 ▸ by simpa using hcr.2 else congrFun hvker ⟨k, hk1, hk2⟩)
  obtain ⟨σ, u, w, M, hu_kr, hw_prop, hM⟩ := exists_rref_coords_from_subspace hri S W₀ hS_dim
    hW₀_dim hW₀S hp'S hp'_dot_pos hW₀p' res₂ hW₀_disj Subtype.val (fun _ _ ↦ rfl) rows
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩)
  let par : BlockParamIdx n a b ri (.oblique j₁ q₂ σ) → ℝ := fun
    | .inl t => p' t.1.1 | .inr (.inl (l₀, t)) => u l₀ t.1 | .inr (.inr (j, l)) => M j l
  have hp_eq : pVecAux b j₁ (fun t ↦ par (Sum.inl t)) yF = p' := funext fun k ↦ by
    dsimp only [pVecAux]; split_ifs with h1 hb
    · exact h1 ▸ hp'j₁.symm
    · have hpy' : ∑ k : Fin n, p' k * yF k = 0 := by
        simpa [p', smul_eq_mul, mul_assoc, Finset.mul_sum] using congrArg ((pF j₁.1)⁻¹ * ·) hpy_dot
      rw [Finset.sum_congr rfl fun t _ ↦ show
        (if ht : t = j₁ then (1 : ℝ) else par (Sum.inl ⟨t, ht⟩)) * yF t.1 = p' t.1 * yF t.1 from
        by split_ifs with ht; exacts [ht ▸ by rw [hp'j₁], rfl]]
      rw [sum_eq_add_sum_ne b (fun t ↦ p' t * yF t), show yF b = 1 from hyb, mul_one] at hpy'
      rw [hb]; linarith
    · rfl
  have hdet2' : det2Aux a b ri (.oblique j₁ q₂ σ) par x.ofLp y.ofLp ≠ 0 := by
    change det2Aux a b ri (.oblique j₁ q₂ σ) par xF yF ≠ 0; simp only [det2Aux, hp_eq]; exact hdet2
  refine ⟨.oblique j₁ q₂ σ, par, hdet2', funext fun j ↦ funext fun k ↦ ?_⟩
  have hbv_eq : blockVecAux a b ri (.oblique j₁ q₂ σ) par xF yF j k =
      (∑ l : Fin ri, M j l • (if h : l.1 = 0 then p' else w ⟨l.1 - 1, by omega⟩)) k := by
    dsimp only [blockVecAux]; rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hp_eq]; congr 1
    by_cases hl : l.1 = 0
    · rw [dite_eq_left hl, dite_eq_left hl]
    · rw [dite_eq_right hl, dite_eq_right hl]
      let l₀ : Fin (ri - 1) := ⟨l.1 - 1, by omega⟩
      have hs_eq : ∀ f : Fin n → ℝ, ∑ s : {s : Fin n // s ≠ a ∧ s ≠ q₂.1},
          w l₀ s.1 * f s.1 = ∑ s : {s : Fin n // s ≠ a ∧ s ≠ q₂.1}, u l₀ s * f s.1 :=
        fun f ↦ Finset.sum_congr rfl fun s _ ↦ congrArg (· * f s.1) (congrFun (hw_prop l₀).2 s)
      have hvx := hW₀x (w l₀) (hw_prop l₀).1; have hvp' := hW₀p' (w l₀) (hw_prop l₀).1
      rw [sum_eq_add_add_sum_ne_ne q₂.2 (fun s ↦ w l₀ s * xF s), hs_eq] at hvx
      rw [sum_eq_add_add_sum_ne_ne q₂.2 (fun s ↦ w l₀ s * p' s), hs_eq] at hvp'
      have hcr := cramer_two_eq (w l₀ a) (w l₀ q₂.1) hdet2 hvx hvp'
      dsimp only [obliqueW, par]; simp only [rrefCoord_eq σ u hu_kr]
      by_cases ht1 : k = a
      · rw [dite_eq_left ht1, ht1]; exact hcr.1.symm
      · rw [dite_eq_right ht1]; by_cases ht2 : k = q₂.1
        · rw [dite_eq_left ht2, ht2]; exact hcr.2.symm
        · rw [dite_eq_right ht2]; exact (congrFun (hw_prop l₀).2 ⟨k, ht1, ht2⟩).symm
  rw [hbv_eq, ← hM j]

private lemma exists_blockChoice_of_orth {n ri : ℕ} (hri : 0 < ri)
    {a b : Fin n} {x y : EuclideanSpace ℝ (Fin n)} (hxa : x a = 1) (hyb : y b = 1)
    {rows : Fin ri → Fin n → ℝ} (hrows : LinearIndependent ℝ rows)
    (horth : ⟪(Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j))).starProjection x,
      y⟫_ℝ = 0) :
    ∃ (ch : BlockChoice n a b ri) (par : BlockParamIdx n a b ri ch → ℝ),
      det2Aux a b ri ch par x.ofLp y.ofLp ≠ 0 ∧ blockVecAux a b ri ch par x.ofLp y.ofLp = rows := by
  let W := Submodule.span ℝ (Set.range fun j ↦ WithLp.toLp 2 (rows j))
  have hS_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range rows)) = ri := by
    rw [finrank_span_eq_card hrows, Fintype.card_fin]
  by_cases hp0 : W.starProjection x = 0
  · refine ⟨.orth, fun q ↦ rows q.1 q.2.1, one_ne_zero, funext fun j ↦ funext fun k ↦ ?_⟩
    have hx_orth : x ∈ Wᗮ := by
      simpa [hp0] using Submodule.sub_starProjection_mem_orthogonal (K := W) x
    have hdot := (Submodule.mem_orthogonal W x).mp hx_orth _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [show x = WithLp.toLp 2 x.ofLp from rfl, inner_toLp_eq_sum] at hdot
    dsimp only [blockVecAux]; by_cases hk : k = a
    · rw [dite_eq_left hk, hk]
      rw [sum_eq_add_sum_ne a (fun t ↦ rows j t * x.ofLp t), hxa, mul_one] at hdot; linarith
    · rw [dite_eq_right hk]
  · by_cases hxW : x ∈ W
    · exact exists_blockChoice_contains hri hxa hS_dim ((mem_span_rows_iff rows x.ofLp).mpr hxW)
    · exact exists_blockChoice_oblique hri hxa hyb hS_dim hxW hp0 horth

private lemma exists_config_mem_image_of_not_doesSubspacePhaseRetrieval {n : ℕ}
    (r : Fin (2 * n - 1) → ℕ) (hr : ∀ i, 0 < r i ∧ r i < n)
    {A : Ambient n r} (hA : ∀ i : Fin (2 * n - 1), LinearIndependent ℝ (rowVec A i))
    (hfail : ¬ DoesSubspacePhaseRetrieval ℝ (subspaceFam A)) :
    ∃ c : Config n r, A ∈ paramMap c '' openDom c := by
  classical
  rw [doesSubspacePhaseRetrieval_iff_span_starProjection] at hfail; push Not at hfail
  obtain ⟨x₀, hx₀, hne_top⟩ := hfail
  set S₀ := Submodule.span ℝ (Set.range fun i : Fin (2 * n - 1) ↦
    (subspaceFam A i).starProjection x₀)
  obtain ⟨y₀, hy₀S, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hne_top (S₀.orthogonal_eq_bot_iff.mp hbot))
  obtain ⟨a, ha⟩ : ∃ a : Fin n, x₀ a ≠ 0 := by by_contra h; push Not at h; exact hx₀ (PiLp.ext h)
  obtain ⟨b, hb⟩ : ∃ b : Fin n, y₀ b ≠ 0 := by by_contra h; push Not at h; exact hy₀ (PiLp.ext h)
  let x := (x₀ a)⁻¹ • x₀; let y := (y₀ b)⁻¹ • y₀
  have hxa : x a = 1 := by simp [x, inv_mul_cancel₀ ha]
  have hyb : y b = 1 := by simp [y, inv_mul_cancel₀ hb]
  have hxy_orth : ∀ i : Fin (2 * n - 1), ⟪(subspaceFam A i).starProjection x, y⟫_ℝ = 0 := fun i ↦ by
    have h0 := (Submodule.mem_orthogonal S₀ y₀).mp hy₀S _ (Submodule.subset_span ⟨i, rfl⟩)
    simp [x, y, map_smul, inner_smul_left, inner_smul_right, h0]
  choose ch par hdet hblock using fun i : Fin (2 * n - 1) ↦
    exists_blockChoice_of_orth (hr i).1 hxa hyb (hA i) (hxy_orth i)
  let c : Config n r := ⟨a, b, ch⟩
  let θ : ParamVec n r c := fun
    | .inl t => x t.1 | .inr (.inl t) => y t.1 | .inr (.inr ⟨i, s⟩) => par i s
  have hxVec : xVec c θ = x.ofLp := funext fun _ ↦ by
    dsimp [xVec]; split_ifs with h; exacts [h ▸ hxa.symm, rfl]
  have hyVec : yVec c θ = y.ofLp := funext fun _ ↦ by
    dsimp [yVec]; split_ifs with h; exacts [h ▸ hyb.symm, rfl]
  refine ⟨c, θ, fun i ↦ ?_, funext fun ⟨i, j, k⟩ ↦ ?_⟩
  · simpa [c, θ, hxVec, hyVec] using hdet i
  · change blockVecAux a b (r i) (ch i) (par i) (xVec c θ) (yVec c θ) j k = rowVec A i j k
    rw [hxVec, hyVec, hblock i]

private lemma exists_doesSubspacePhaseRetrieval_finrank_eq_euclideanSpace
    (n : ℕ) (hn : 2 ≤ n) (r : Fin (2 * n - 1) → ℕ) (hr : ∀ i, 0 < r i ∧ r i < n) :
    ∃ W : Fin (2 * n - 1) → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, Module.finrank ℝ (W i) = r i) ∧ DoesSubspacePhaseRetrieval ℝ W := by
  classical
  let U : Set (Ambient n r) := {A | ∀ i : Fin (2 * n - 1), LinearIndependent ℝ (rowVec A i)}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin (2 * n - 1), ⋃ σ : Fin (r i) ↪ Fin n,
        {A : Ambient n r | (Matrix.of fun j l ↦ rowVec A i j (σ l)).det ≠ 0} from by
      ext A; simp [U, linearIndependent_iff_exists_submatrix_det_ne_zero]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iUnion fun σ ↦
      isOpen_ne_fun (Continuous.matrix_det (continuous_pi fun _ ↦ continuous_pi fun _ ↦
        continuous_apply _)) continuous_const
  have hU_ne : U.Nonempty := by
    let A₀ : Ambient n r := fun q ↦ if q.2.1.1 = q.2.2.1 then 1 else 0
    refine ⟨A₀, fun i ↦ ?_⟩; rw [Fintype.linearIndependent_iff]; intro c hc j₀
    have heval := congrFun hc ⟨j₀.1, lt_trans j₀.2 (hr i).2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rowVec, A₀] at heval
    have hsingle : ∑ j : Fin (r i), c j * (if j.1 = j₀.1 then (1 : ℝ) else 0) = c j₀ :=
      (Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        simp [show j.1 ≠ j₀.1 from fun h ↦ hj (Fin.ext h)])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    rwa [hsingle] at heval
  have _ : MeasureTheory.Measure.IsAddHaarMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (Ambient n r)) :=
    MeasureTheory.isAddHaarMeasure_volume_pi _
  have hbad_null : MeasureTheory.volume (⋃ c : Config n r, paramMap c '' openDom c) = 0 :=
    MeasureTheory.measure_iUnion_null fun c ↦
      (differentiableOn_paramMap c).addHaar_image_eq_zero_of_finrank_lt_finrank
        MeasureTheory.volume (finrank_paramVec_lt_ambient hn r hr c)
  have hnot_sub : ¬ U ⊆ ⋃ c : Config n r, paramMap c '' openDom c := fun hsub ↦ by
    have hle : MeasureTheory.volume U ≤
        MeasureTheory.volume (⋃ c : Config n r, paramMap c '' openDom c) :=
      MeasureTheory.measure_mono hsub
    rw [hbad_null] at hle; exact (hU_open.measure_pos _ hU_ne).ne' (le_antisymm hle bot_le)
  obtain ⟨A, hAU, hAnbad⟩ := Set.not_subset.mp hnot_sub
  refine ⟨subspaceFam A, fun i ↦ ?_, by
    by_contra hfail
    obtain ⟨c, hc⟩ := exists_config_mem_image_of_not_doesSubspacePhaseRetrieval r hr hAU hfail
    exact hAnbad (Set.mem_iUnion.mpr ⟨c, hc⟩)⟩
  let eLp : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  rw [subspaceFam, finrank_span_eq_card (show LinearIndependent ℝ
    (fun j : Fin (r i) ↦ WithLp.toLp 2 (rowVec A i j)) from
      (hAU i).map' eLp.toLinearMap eLp.ker), Fintype.card_fin]

/-! ### General Hilbert-space existence and minimal counts -/

private lemma starProjection_map_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (K : Submodule ℝ H₁) (x : H₁) :
    (K.map e.toLinearMap).starProjection (e x) = e (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (K.orthogonalProjectionOnto x).2) fun w hw ↦ ?_
  rcases hw with ⟨u, hu, rfl⟩; rw [← map_sub]
  change ⟪e (x - K.starProjection x), e u⟫_ℝ = 0
  rw [e.inner_map_map, real_inner_comm]
  exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) u hu

private lemma doesSubspacePhaseRetrieval_map_linearIsometryEquiv {H₁ H₂ I : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) {W : I → Submodule ℝ H₁} (hW : DoesSubspacePhaseRetrieval ℝ W) :
    DoesSubspacePhaseRetrieval ℝ (fun i ↦ (W i).map e.toLinearMap) := by
  rw [doesSubspacePhaseRetrieval_real_iff] at hW ⊢; intro x y hxy
  have hxy' : ∀ i, ‖(W i).starProjection (e.symm x)‖ = ‖(W i).starProjection (e.symm y)‖ :=
    fun i ↦ by
      have hx : ((W i).map e.toLinearMap).starProjection x = e ((W i).starProjection (e.symm x)) :=
        by simpa using starProjection_map_linearIsometryEquiv e (W i) (e.symm x)
      have hy : ((W i).map e.toLinearMap).starProjection y = e ((W i).starProjection (e.symm y)) :=
        by simpa using starProjection_map_linearIsometryEquiv e (W i) (e.symm y)
      simpa [hx, hy, e.norm_map] using hxy i
  rcases hW (e.symm x) (e.symm y) hxy' with heq | heq
  · exact Or.inl (e.symm.injective heq)
  · exact Or.inr (e.symm.injective (by simpa using heq))

/-- For every finite-dimensional real inner product space `H` of dimension `n` and every dimension
tuple `r : Fin (2 * n - 1) → ℕ` with `0 < r i < n`, there exists a family of `2 * n - 1` subspaces
of `H` with `Module.finrank ℝ (W i) = r i` that performs real subspace phase retrieval. -/
theorem exists_doesSubspacePhaseRetrieval_finrank_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {n : ℕ} (hdim : Module.finrank ℝ H = n)
    (r : Fin (2 * n - 1) → ℕ) (hr : ∀ i, 0 < r i ∧ r i < n) :
    ∃ W : Fin (2 * n - 1) → Submodule ℝ H,
      (∀ i, Module.finrank ℝ (W i) = r i) ∧ DoesSubspacePhaseRetrieval ℝ W := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · have : Subsingleton H := Module.finrank_zero_iff.mp hdim
      refine ⟨fun _ ↦ ⊥, fun i ↦ i.elim0, ?_⟩
      rw [doesSubspacePhaseRetrieval_real_iff]; intro x y _; exact Or.inl (Subsingleton.elim x y)
    · have h0 := hr ⟨0, by decide⟩; omega
  · obtain ⟨W, hWdim, hWpr⟩ :=
      exists_doesSubspacePhaseRetrieval_finrank_eq_euclideanSpace n hn2 r hr
    let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] H :=
      ((stdOrthonormalBasis ℝ H).reindex (finCongr hdim)).repr.symm
    exact ⟨fun i ↦ (W i).map e.toLinearMap,
      fun i ↦ by rw [LinearEquiv.finrank_map_eq e.toLinearEquiv, hWdim i],
      doesSubspacePhaseRetrieval_map_linearIsometryEquiv e hWpr⟩

private lemma realSubspacePhaseRetrievalMinCount_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ∃ W : Fin (2 * n - 1) → Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) ∧
        DoesSubspacePhaseRetrieval ℝ W := by
  obtain ⟨W, hWdim, hWpr⟩ := exists_doesSubspacePhaseRetrieval_finrank_eq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) (fun _ ↦ 1) (fun _ ↦ ⟨Nat.one_pos, hn⟩)
  exact ⟨W, fun i ↦ by rw [hWdim i]; exact ⟨Nat.one_pos, hn⟩, hWpr⟩

/-- Real subspace phase retrieval in `ℝ^n` (`n ≥ 2`) is achievable with `2 * n - 1` proper
nonzero subspaces. -/
theorem realSubspacePhaseRetrievalMinCount_le_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    RealSubspacePhaseRetrievalMinCount n ≤ 2 * n - 1 :=
  Nat.sInf_le (realSubspacePhaseRetrievalMinCount_nonempty hn)

private lemma realSubspacePhaseRetrievalMinCount_eq_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n)
    (hlb : ∀ m (W : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ i, 0 < Module.finrank ℝ (W i) ∧ Module.finrank ℝ (W i) < n) →
      DoesSubspacePhaseRetrieval ℝ W → 2 * n - 1 ≤ m) :
    RealSubspacePhaseRetrievalMinCount n = 2 * n - 1 := by
  refine le_antisymm (realSubspacePhaseRetrievalMinCount_le_two_mul_sub_one hn) ?_
  rw [realSubspacePhaseRetrievalMinCount_def]
  exact le_csInf ⟨2 * n - 1, realSubspacePhaseRetrievalMinCount_nonempty hn⟩
    fun m ⟨W, hprop, hW⟩ ↦ hlb m W hprop hW

/-- The minimum number of proper nonzero subspaces performing real subspace phase retrieval in
`ℝ^2` is `3`. -/
theorem realSubspacePhaseRetrievalMinCount_two_eq_three :
    RealSubspacePhaseRetrievalMinCount 2 = 3 :=
  realSubspacePhaseRetrievalMinCount_eq_two_mul_sub_one (by decide) fun m W hprop hW ↦ by
    simpa [Fintype.card_fin] using
      hW.three_le_card_of_finrank_eq_two (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hprop

/-- The minimum number of proper nonzero subspaces performing real subspace phase retrieval in
`ℝ^3` is `5`. -/
theorem realSubspacePhaseRetrievalMinCount_three_eq_five :
    RealSubspacePhaseRetrievalMinCount 3 = 5 :=
  realSubspacePhaseRetrievalMinCount_eq_two_mul_sub_one (by decide) fun m W hprop hW ↦ by
    simpa [Fintype.card_fin] using
      hW.five_le_card_of_finrank_eq_three (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hprop

/-- Real subspace phase retrieval in `ℝ^4` is achievable with `6` proper nonzero subspaces. -/
theorem realSubspacePhaseRetrievalMinCount_four_le_six :
    RealSubspacePhaseRetrievalMinCount 4 ≤ 6 :=
  Nat.sInf_le (let ⟨W, hWdim, hWpr⟩ := exists_six_twoDim_subspace_phaseRetrieval_finFour
    ⟨W, fun i ↦ by rw [hWdim i]; decide, hWpr⟩)

end InnerProductSpace
