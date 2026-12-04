module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicKleiner
public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicExistence
public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Schreier

/-!
# Harmonic Representation and Stabilizer-Quotient Volume Bounds

Construction (under standard Lean axioms) of the linear representation of a vertex-transitive
automorphism subgroup
`H ≤ (G ≃g G)` on the finite-dimensional space `LipschitzHarmonic G` and its normed quotient
`HarmonicQuot G := LipschitzHarmonic G ⧸ constHarmonicSubmodule G`, finiteness of vertex
stabilizer images, general finite-generation and weakly-polynomial growth transfer to quotients
with finite stabilizer images, and realization as a norm-preserving matrix representation.

## Main declarations

* `SimpleGraph.HarmonicQuot`, `SimpleGraph.tildeRho`, `SimpleGraph.rho`,
  `SimpleGraph.quotLipNorm`: harmonic representations and invariant quotient Lipschitz norm.
* `SimpleGraph.finite_tildeRho_stabilizer`, `SimpleGraph.finite_rho_stabilizer`: finiteness of
  vertex stabilizer images on Lipschitz harmonic functions.
* `SimpleGraph.exists_isFiniteSymmGenSet_range_of_finite_stabilizer_image`,
  `SimpleGraph.exists_isFiniteSymmGenSet_weaklyPolynomial_of_finite_stabilizer_image`,
  `SimpleGraph.fg_range_of_finiteIndex_ker_stabilizer`: general transfer of finite generation and
  weakly polynomial growth from a vertex-transitive graph action to group homomorphic images.
* `SimpleGraph.exists_matrix_rep_of_weaklyPolynomial`: norm-preserving real matrix representation
  of `H` on `ℝ^r` (`r ≥ 1`) with the same kernel as `rho`.
-/

@[expose] public section

open Set Finset BigOperators
open scoped Pointwise Matrix

namespace SimpleGraph

section HarmonicRepDefs

variable {V : Type*} {G : SimpleGraph V}

/-- The quotient of `LipschitzHarmonic G` by the submodule of constant functions. -/
abbrev HarmonicQuot (G : SimpleGraph V) [G.LocallyFinite] : Type _ :=
  LipschitzHarmonic G ⧸ constHarmonicSubmodule G

/-- Left linear representation `H →* (LipschitzHarmonic G ≃ₗ[ℝ] LipschitzHarmonic G)` given by
`(tildeRho G H h f) x = f (h⁻¹ • x)`. -/
def tildeRho (G : SimpleGraph V) [G.LocallyFinite] (H : Subgroup (G ≃g G)) :
    H →* (LipschitzHarmonic G ≃ₗ[ℝ] LipschitzHarmonic G) where
  toFun h :=
    { toFun := fun f ↦ ⟨fun x ↦ f.1 (h⁻¹ • x),
        isHarmonic_comp_iso (h⁻¹ : H).1 f.2.1,
        isLipschitzFunc_comp_iso (h⁻¹ : H).1 f.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun x ↦ f.1 (h • x),
        isHarmonic_comp_iso h.1 f.2.1,
        isLipschitzFunc_comp_iso h.1 f.2.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp) }
  map_one' := LinearEquiv.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    change f.1 ((1 : H)⁻¹ • x) = f.1 x; simp)
  map_mul' g h := LinearEquiv.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    change f.1 ((g * h)⁻¹ • x) = f.1 (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul])

@[simp]
theorem tildeRho_apply_coe [G.LocallyFinite] (H : Subgroup (G ≃g G)) (h : H)
    (f : LipschitzHarmonic G) (x : V) :
    (tildeRho G H h f).1 x = f.1 (h⁻¹ • x) := rfl

lemma tildeRho_const_mem [G.LocallyFinite] (H : Subgroup (G ≃g G)) (h : H)
    {f : LipschitzHarmonic G} (hf : f ∈ constHarmonicSubmodule G) :
    tildeRho G H h f ∈ constHarmonicSubmodule G := by
  rcases hf with ⟨c, hc⟩
  exact ⟨c, fun x ↦ hc (h⁻¹ • x)⟩

/-- Induced quotient representation `H →* (HarmonicQuot G ≃ₗ[ℝ] HarmonicQuot G)`. -/
def rho (G : SimpleGraph V) [G.LocallyFinite] (H : Subgroup (G ≃g G)) :
    H →* (HarmonicQuot G ≃ₗ[ℝ] HarmonicQuot G) where
  toFun h :=
    { toFun := Submodule.mapQ (constHarmonicSubmodule G) (constHarmonicSubmodule G)
        (tildeRho G H h).toLinearMap fun f hf ↦ tildeRho_const_mem H h hf
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := Submodule.mapQ (constHarmonicSubmodule G) (constHarmonicSubmodule G)
        (tildeRho G H h⁻¹).toLinearMap fun f hf ↦ tildeRho_const_mem H h⁻¹ hf
      left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
        change Submodule.Quotient.mk (tildeRho G H h⁻¹ (tildeRho G H h f)) =
          Submodule.Quotient.mk f
        congr 1
        exact Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
        change Submodule.Quotient.mk (tildeRho G H h (tildeRho G H h⁻¹ f)) =
          Submodule.Quotient.mk f
        congr 1
        exact Subtype.ext (funext fun x ↦ by simp) }
  map_one' := LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
    change Submodule.Quotient.mk (tildeRho G H 1 f) = Submodule.Quotient.mk f
    rw [map_one]; rfl
  map_mul' g h := LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
    change Submodule.Quotient.mk (tildeRho G H (g * h) f) =
      Submodule.Quotient.mk (tildeRho G H g (tildeRho G H h f))
    rw [map_mul]; rfl

@[simp]
theorem rho_mk [G.LocallyFinite] (H : Subgroup (G ≃g G)) (h : H) (f : LipschitzHarmonic G) :
    rho G H h (Submodule.Quotient.mk f) = Submodule.Quotient.mk (tildeRho G H h f) := rfl

lemma lipSeminorm_eq_of_sub_const [G.LocallyFinite] {f₁ f₂ : LipschitzHarmonic G}
    (h : f₁ - f₂ ∈ constHarmonicSubmodule G) :
    lipSeminorm G f₁.1 = lipSeminorm G f₂.1 := by
  rcases h with ⟨c, hc⟩
  have hdiff : ∀ x y : V, |f₁.1 x - f₁.1 y| = |f₂.1 x - f₂.1 y| := fun x y ↦ by
    have hx : f₁.1 x - f₂.1 x = c := hc x
    have hy : f₁.1 y - f₂.1 y = c := hc y
    have heq : f₁.1 x - f₁.1 y = f₂.1 x - f₂.1 y := by linarith
    rw [heq]
  have hle : ∀ a b : LipschitzHarmonic G,
      (∀ x y, |a.1 x - a.1 y| = |b.1 x - b.1 y|) → lipSeminorm G a.1 ≤ lipSeminorm G b.1 := by
    intro a b hab
    exact (lipSeminorm_le_iff a.2.2 (lipSeminorm_nonneg b.2.2)).mpr fun x y hadj ↦ by
      rw [hab x y]; exact abs_sub_le_lipSeminorm b.2.2 hadj
  exact le_antisymm (hle f₁ f₂ hdiff) (hle f₂ f₁ fun x y ↦ (hdiff x y).symm)

/-- The `H`-invariant quotient Lipschitz norm on `HarmonicQuot G`. -/
noncomputable def quotLipNorm (G : SimpleGraph V) [G.LocallyFinite] : HarmonicQuot G → ℝ :=
  fun q ↦ Quotient.liftOn' q (fun f : LipschitzHarmonic G ↦ lipSeminorm G f.1) fun f₁ f₂ hrel ↦ by
    have hsub : -f₁ + f₂ ∈ constHarmonicSubmodule G :=
      (QuotientAddGroup.leftRel_apply (s := (constHarmonicSubmodule G).toAddSubgroup)).mp hrel
    have hsub' : f₁ - f₂ ∈ constHarmonicSubmodule G := by
      have : f₁ - f₂ = -(-f₁ + f₂) := by abel
      rw [this]
      exact (constHarmonicSubmodule G).neg_mem hsub
    exact lipSeminorm_eq_of_sub_const hsub'

@[simp]
theorem quotLipNorm_mk [G.LocallyFinite] (f : LipschitzHarmonic G) :
    quotLipNorm G (Submodule.Quotient.mk f) = lipSeminorm G f.1 := rfl

theorem quotLipNorm_nonneg [G.LocallyFinite] (q : HarmonicQuot G) : 0 ≤ quotLipNorm G q :=
  Submodule.Quotient.induction_on _ q fun f ↦ lipSeminorm_nonneg f.2.2

theorem quotLipNorm_eq_zero_iff [G.LocallyFinite] [Nonempty V] (hconn : G.Connected)
    (q : HarmonicQuot G) : quotLipNorm G q = 0 ↔ q = 0 :=
  Submodule.Quotient.induction_on _ q fun f ↦ by
    rw [quotLipNorm_mk, lipSeminorm_eq_zero_iff_const hconn f.2.2,
      ← mem_constHarmonicSubmodule, Submodule.Quotient.mk_eq_zero]

theorem quotLipNorm_add_le [G.LocallyFinite] (q₁ q₂ : HarmonicQuot G) :
    quotLipNorm G (q₁ + q₂) ≤ quotLipNorm G q₁ + quotLipNorm G q₂ :=
  Submodule.Quotient.induction_on _ q₁ fun f₁ ↦
    Submodule.Quotient.induction_on _ q₂ fun f₂ ↦ by
      change quotLipNorm G (Submodule.Quotient.mk (f₁ + f₂)) ≤ _
      rw [quotLipNorm_mk, quotLipNorm_mk, quotLipNorm_mk]
      exact lipSeminorm_add_le f₁.2.2 f₂.2.2

theorem quotLipNorm_smul [G.LocallyFinite] (c : ℝ) (q : HarmonicQuot G) :
    quotLipNorm G (c • q) = |c| * quotLipNorm G q :=
  Submodule.Quotient.induction_on _ q fun f ↦ by
    change quotLipNorm G (Submodule.Quotient.mk (c • f)) = _
    rw [quotLipNorm_mk, quotLipNorm_mk]
    exact lipSeminorm_smul c f.2.2

theorem quotLipNorm_rho [G.LocallyFinite] (H : Subgroup (G ≃g G)) (h : H) (q : HarmonicQuot G) :
    quotLipNorm G (rho G H h q) = quotLipNorm G q :=
  Submodule.Quotient.induction_on _ q fun f ↦ by
    rw [rho_mk, quotLipNorm_mk, quotLipNorm_mk]
    exact lipSeminorm_comp_iso (h⁻¹ : H).1 f.1

end HarmonicRepDefs

section StabilizerFinitenessAndTransfer

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite-dimensional space of Lipschitz harmonic functions is separated by evaluation on
a finite set of vertices. -/
theorem exists_eval_injective_finset [G.LocallyFinite] [Module.Finite ℝ (LipschitzHarmonic G)] :
    ∃ F : Finset V, ∀ f : LipschitzHarmonic G, (∀ x ∈ F, f.1 x = 0) → f = 0 := by
  classical
  let K : Finset V → Submodule ℝ (LipschitzHarmonic G) := fun F ↦
    { carrier := {f | ∀ x ∈ F, f.1 x = 0}
      add_mem' := fun ha hb x hx ↦ by simp [ha x hx, hb x hx]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha x hx ↦ by simp [ha x hx] }
  have hstep : ∀ n : ℕ, ∀ F : Finset V, Module.finrank ℝ (K F) ≤ n →
      ∃ F' : Finset V, K F' = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro F hle
      refine ⟨F, ?_⟩
      by_contra hne
      obtain ⟨f, hf, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hpos : 0 < Module.finrank ℝ (K F) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨f, hf⟩, 0, by simp [hfne]⟩⟩
      omega
    | succ n ih =>
      intro F hle
      by_cases hbot : K F = ⊥
      · exact ⟨F, hbot⟩
      · obtain ⟨f, hfK, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hex : ∃ v : V, f.1 v ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hfne (Subtype.ext (funext h0))
        obtain ⟨v, hv⟩ := hex
        have hlt : K (insert v F) < K F := by
          refine lt_of_le_of_ne (fun g hg x hx ↦ hg x (Finset.mem_insert_of_mem hx)) fun heq ↦ ?_
          have hf_in : f ∈ K (insert v F) := heq ▸ hfK
          exact hv (hf_in v (Finset.mem_insert_self v F))
        have hrank_lt : Module.finrank ℝ (K (insert v F)) < Module.finrank ℝ (K F) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        exact ih (insert v F) (by omega)
  obtain ⟨F, hF⟩ := hstep (Module.finrank ℝ (K ∅)) ∅ le_rfl
  refine ⟨F, fun f hf ↦ ?_⟩
  have hmem : f ∈ K F := hf
  rw [hF] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- Finiteness of the image of a vertex stabilizer under `tildeRho` when `LipschitzHarmonic G` is
finite-dimensional. -/
theorem finite_tildeRho_stabilizer [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) [Module.Finite ℝ (LipschitzHarmonic G)]
    (H : Subgroup (G ≃g G)) (x₀ : V) :
    (tildeRho G H '' (MulAction.stabilizer H x₀ : Set H)).Finite := by
  classical
  obtain ⟨F, hF⟩ := exists_eval_injective_finset (G := G)
  let R : ℕ := F.sup (fun x ↦ G.dist x₀ x)
  let B := ballFinset hΔ R x₀
  have hFB : F ⊆ B := fun x hx ↦ by
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ x).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun z ↦ G.dist x₀ z) hx)
  let res : MulAction.stabilizer H x₀ → (B → V) := fun s x ↦ s.1⁻¹ • x.1
  have hres_maps : ∀ s : MulAction.stabilizer H x₀, ∀ x : B, res s x ∈ B := by
    intro s x
    have hxB := x.2
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm] at hxB ⊢
    have hfix : s.1⁻¹ • x₀ = x₀ := inv_smul_eq_iff.mpr s.2.symm
    have heq : G.edist x₀ (s.1⁻¹ • x.1) = G.edist x₀ x.1 := by
      calc G.edist x₀ (s.1⁻¹ • x.1) = G.edist (s.1⁻¹ • x₀) (s.1⁻¹ • x.1) := by rw [hfix]
        _ = G.edist x₀ x.1 := (s.1⁻¹ : H).1.edist_eq x₀ x.1
    rwa [heq]
  let resB : MulAction.stabilizer H x₀ → (B → B) := fun s x ↦ ⟨res s x, hres_maps s x⟩
  have hfactor : ∀ s₁ s₂ : MulAction.stabilizer H x₀, resB s₁ = resB s₂ →
      tildeRho G H s₁.1 = tildeRho G H s₂.1 := by
    intro s₁ s₂ hEq
    refine LinearEquiv.ext fun f ↦ ?_
    have hsub : tildeRho G H s₁.1 f - tildeRho G H s₂.1 f = 0 := by
      refine hF _ fun x hx ↦ ?_
      have h12 : s₁.1⁻¹ • x = s₂.1⁻¹ • x :=
        congrArg Subtype.val (congrFun hEq ⟨x, hFB hx⟩)
      simp only [Submodule.coe_sub, Pi.sub_apply, tildeRho_apply_coe, h12, sub_self]
    exact sub_eq_zero.mp hsub
  have hfin : (Set.range (fun s : MulAction.stabilizer H x₀ ↦ tildeRho G H s.1)).Finite := by
    let g : Set.range resB → (LipschitzHarmonic G ≃ₗ[ℝ] LipschitzHarmonic G) :=
      fun y ↦ tildeRho G H y.2.choose.1
    have hsub_range : Set.range (fun s : MulAction.stabilizer H x₀ ↦ tildeRho G H s.1) ⊆
        Set.range g := by
      rintro _ ⟨s, rfl⟩
      refine ⟨⟨resB s, ⟨s, rfl⟩⟩, ?_⟩
      exact hfactor _ s (⟨s, rfl⟩ : ∃ t, resB t = resB s).choose_spec
    exact (Set.finite_range g).subset hsub_range
  convert hfin using 1
  ext φ
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩

/-- Finiteness of the image of a vertex stabilizer under `rho` when `LipschitzHarmonic G` is
finite-dimensional. -/
theorem finite_rho_stabilizer [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) [Module.Finite ℝ (LipschitzHarmonic G)]
    (H : Subgroup (G ≃g G)) (x₀ : V) :
    (rho G H '' (MulAction.stabilizer H x₀ : Set H)).Finite := by
  have htilde := finite_tildeRho_stabilizer hΔ hconn H x₀
  have hfac : ∀ h₁ h₂ : H, tildeRho G H h₁ = tildeRho G H h₂ → rho G H h₁ = rho G H h₂ := by
    intro h₁ h₂ hEq
    exact LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun f ↦ by
      rw [rho_mk, rho_mk, hEq]
  let St : Set H := MulAction.stabilizer H x₀
  let img := tildeRho G H '' St
  have hsub : rho G H '' St ⊆
      Set.range (fun y : img ↦ rho G H y.2.choose) := by
    rintro _ ⟨h, hh, rfl⟩
    have hy : tildeRho G H h ∈ img := ⟨h, hh, rfl⟩
    refine ⟨⟨tildeRho G H h, hy⟩, ?_⟩
    exact hfac _ h hy.choose_spec.2
  have : Finite img := htilde.to_subtype
  exact (Set.finite_range _).subset hsub

/-- Step generators from `B(1, x₀)` decompose every `h ∈ H` as `w * s` with
`w ∈ S_step^(d(x₀, h•x₀))` and `s ∈ stabilizer H x₀`. -/
private lemma exists_step_gen_decomp {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V) (x₀ : V) :
    ∃ S_step : Set H, S_step.Finite ∧ (1 : H) ∈ S_step ∧ S_step⁻¹ = S_step ∧
      (∀ g ∈ S_step, G.dist x₀ (g • x₀) ≤ 1) ∧
      ∀ h : H, ∃ w ∈ S_step ^ (G.dist x₀ (h • x₀)),
        ∃ s ∈ MulAction.stabilizer H x₀, h = w * s := by
  classical
  let B₁ := ballFinset hΔ 1 x₀
  choose gy hgy using fun y : V ↦ hpre.exists_smul_eq x₀ y
  let raw : Set H := gy '' (B₁ : Set V)
  let S_step : Set H := insert 1 (raw ∪ raw⁻¹)
  have hfin : S_step.Finite := by
    have hraw : raw.Finite := (Finset.finite_toSet B₁).image gy
    exact (hraw.union hraw.inv).insert 1
  have h1 : (1 : H) ∈ S_step := Set.mem_insert 1 _
  have hsymm : S_step⁻¹ = S_step := by
    ext g
    simp only [S_step, Set.mem_inv, Set.mem_insert_iff, Set.mem_union, inv_eq_one, inv_inv]
    tauto
  have hdist : ∀ g ∈ S_step, G.dist x₀ (g • x₀) ≤ 1 := by
    intro g hg
    rcases hg with rfl | (⟨y, hy, rfl⟩ | ⟨y, hy, hinv⟩)
    · simp
    · rw [hgy y]
      rw [Finset.mem_coe, mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ y).coe_dist_eq_edist] at hy
      exact Nat.cast_le.mp hy
    · have hgy_inv : g • x₀ = (gy y)⁻¹ • x₀ := by
        have : g = (gy y)⁻¹ := by
          rw [← inv_inv g, ← hinv]
        rw [this]
      rw [hgy_inv]
      have hd : G.dist x₀ ((gy y)⁻¹ • x₀) = G.dist x₀ y := by
        calc G.dist x₀ ((gy y)⁻¹ • x₀)
            = G.dist ((gy y).1 x₀) ((gy y).1 ((gy y)⁻¹ • x₀)) := ((gy y).1.dist_eq _ _).symm
          _ = G.dist y x₀ := by
              have h1' : (gy y).1 x₀ = y := hgy y
              have h2' : (gy y).1 ((gy y)⁻¹ • x₀) = x₀ := smul_inv_smul (gy y) x₀
              rw [h1', h2']
          _ = G.dist x₀ y := G.dist_comm
      rw [hd]
      rw [Finset.mem_coe, mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ y).coe_dist_eq_edist] at hy
      exact Nat.cast_le.mp hy
  have hreach : ∀ (d : ℕ) (v : V), G.dist x₀ v ≤ d → ∃ w ∈ S_step ^ d, w • x₀ = v := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hv0 : v = x₀ := (hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)).symm
      exact ⟨1, by simp [pow_zero], by simp [hv0]⟩
    | succ d ih =>
      intro v hv
      by_cases hle : G.dist x₀ v ≤ d
      · obtain ⟨w, hw, hwx⟩ := ih v hle
        exact ⟨w, Set.pow_subset_pow_right h1 (Nat.le_succ d) hw, hwx⟩
      · have hdist_eq : G.dist x₀ v = d + 1 := by omega
        obtain ⟨p, hp⟩ := exists_isGeodesicList hconn x₀ v
        have hlen : p.length = d + 2 := by rw [hp.1, hdist_eq]
        let u : V := p[d]'(by omega)
        have hp0 : p[0]'(by omega) = x₀ := by
          have hh := hp.2.1
          cases p with
          | nil => simp at hh
          | cons a l => simpa using hh
        have hplast : p[d + 1]'(by omega) = v := by
          have hl := hp.2.2.1
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
          have hidx : p.length - 1 = d + 1 := by omega
          simpa [hidx] using Option.some.inj hl
        have hdu : G.dist x₀ u ≤ d := by
          have hwalk : ∀ k (hk : k < p.length), G.dist (p[0]'(by omega)) (p[k]'hk) ≤ k := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ihk =>
              intro hk
              have hadj : G.Adj (p[k]'(by omega)) (p[k + 1]'hk) := hp.2.2.2 k hk
              have h1' : G.dist (p[k]'(by omega)) (p[k + 1]'hk) ≤ 1 :=
                G.dist_le (Walk.cons hadj Walk.nil)
              have htri := hconn.dist_triangle (u := p[0]'(by omega))
                (v := p[k]'(by omega)) (w := p[k + 1]'hk)
              have hprev := ihk (by omega)
              omega
          simpa [hp0, u] using hwalk d (by omega)
        obtain ⟨w, hw, hwu⟩ := ih u hdu
        have hadj_uv : G.Adj u v := by simpa [u, hplast] using hp.2.2.2 d (by omega)
        let y : V := w⁻¹ • v
        have hyB : y ∈ B₁ := by
          rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
            ← (hconn x₀ y).coe_dist_eq_edist]
          have hadj_y : G.Adj x₀ y := by
            have h1' : G.Adj (w⁻¹.1 u) (w⁻¹.1 v) := w⁻¹.1.map_rel_iff.mpr hadj_uv
            have hwu' : w⁻¹ • u = x₀ := inv_smul_eq_iff.mpr hwu.symm
            change G.Adj (w⁻¹ • u) (w⁻¹ • v) at h1'
            rwa [hwu'] at h1'
          exact Nat.cast_le.mpr (G.dist_le (Walk.cons hadj_y Walk.nil))
        refine ⟨w * gy y, ?_, ?_⟩
        · rw [pow_succ]
          exact ⟨w, hw, gy y, Set.mem_insert_of_mem _ (Or.inl ⟨y, hyB, rfl⟩), rfl⟩
        · rw [mul_smul, hgy y, smul_inv_smul]
  refine ⟨S_step, hfin, h1, hsymm, hdist, fun h ↦ ?_⟩
  obtain ⟨w, hw, hwx⟩ := hreach (G.dist x₀ (h • x₀)) (h • x₀) le_rfl
  refine ⟨w, hw, w⁻¹ * h, ?_, (mul_inv_cancel_left w h).symm⟩
  change (w⁻¹ * h) • x₀ = x₀
  rw [mul_smul, ← hwx, inv_smul_smul]

/-- **Stabilizer-quotient finite generation and volume transfer**: for any group homomorphism
`φ : H →* Q` whose image of the vertex stabilizer `MulAction.stabilizer H x₀` is finite,
`φ.range` admits a finite symmetric generating set `S` containing `1` whose Cayley growth is
bounded by `|φ(H_{x₀})| * |B_G(n, x₀)|`. -/
theorem exists_isFiniteSymmGenSet_range_of_finite_stabilizer_image {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (x₀ : V) {Q : Type*} [Group Q]
    (φ : H →* Q) (hstab : (φ '' (MulAction.stabilizer H x₀ : Set H)).Finite) :
    ∃ S : Set φ.range, Group.IsFiniteSymmGenSet S ∧
      ∀ n : ℕ, Group.cayleyGrowth S n ≤
        (φ '' (MulAction.stabilizer H x₀ : Set H)).ncard * (G.vertexMetricBall n x₀).ncard := by
  classical
  obtain ⟨S_step, hSfin, hS1, hSsymm, hSdist, hdecomp⟩ :=
    exists_step_gen_decomp hΔ hconn hpre x₀
  let St : Set H := MulAction.stabilizer H x₀
  let U : Set H := S_step ∪ St
  let φr : H →* φ.range := φ.rangeRestrict
  let S : Set φ.range := φr '' U
  have hSt_img : (φr '' St).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ (Subtype.val_injective.injOn)
    simpa [Set.image_image, φr] using hstab
  have hS_fin : S.Finite := by
    rw [show S = (φr '' S_step) ∪ (φr '' St) from Set.image_union φr S_step St]
    exact (hSfin.image φr).union hSt_img
  have hS_one : (1 : φ.range) ∈ S := ⟨1, Or.inl hS1, map_one φr⟩
  have hU_symm : U⁻¹ = U := by
    ext g
    simp only [U, St, Set.mem_inv, Set.mem_union, SetLike.mem_coe]
    constructor
    · rintro (h | h)
      · left; exact hSsymm ▸ Set.inv_mem_inv.mpr h
      · right; exact (MulAction.stabilizer H x₀).inv_mem_iff.mp h
    · rintro (h | h)
      · left; exact hSsymm ▸ h
      · right; exact (MulAction.stabilizer H x₀).inv_mem h
  have hS_symm : S⁻¹ = S := by
    ext q
    simp only [S, Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨g, hg, hgq⟩
      refine ⟨g⁻¹, hU_symm ▸ Set.inv_mem_inv.mpr hg, ?_⟩
      rw [map_inv, hgq, inv_inv]
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g⁻¹, hU_symm ▸ Set.inv_mem_inv.mpr hg, map_inv φr g⟩
  have hS_gen : Subgroup.closure S = ⊤ := by
    refine top_unique fun q _ ↦ ?_
    rcases q.2 with ⟨h, hh⟩
    obtain ⟨w, hw, s, hs, rfl⟩ := hdecomp h
    have hq_eq : q = φr w * φr s := Subtype.ext (by simpa [φr] using hh.symm)
    rw [hq_eq]
    have hw_mem : φr w ∈ Subgroup.closure S := by
      have hpow : ∀ (k : ℕ) {x : H}, x ∈ S_step ^ k → φr x ∈ Subgroup.closure S := by
        intro k
        induction k with
        | zero =>
          intro x hx; rcases Set.mem_singleton_iff.mp (pow_zero S_step ▸ hx) with rfl
          rw [map_one]; exact one_mem _
        | succ k ih =>
          intro x hx
          rcases (pow_succ S_step k ▸ hx) with ⟨a, ha, b, hb, rfl⟩
          rw [map_mul]
          exact mul_mem (ih ha) (Subgroup.subset_closure ⟨b, Or.inl hb, rfl⟩)
      exact hpow _ hw
    exact mul_mem hw_mem (Subgroup.subset_closure ⟨s, Or.inr hs, rfl⟩)
  have hS_set : Group.IsFiniteSymmGenSet S := ⟨hS_fin, hS_one, hS_symm, hS_gen⟩
  have hU_dist : ∀ g ∈ U, G.dist x₀ (g • x₀) ≤ 1 := by
    rintro g (hg | hg)
    · exact hSdist g hg
    · have : g • x₀ = x₀ := hg; rw [this]; simp
  have hpow_img : ∀ n : ℕ, S ^ n = φr '' (U ^ n) := by
    intro n
    induction n with
    | zero =>
      ext q
      simp only [pow_zero, Set.mem_one, Set.mem_image]
      constructor
      · rintro rfl; exact ⟨1, rfl, map_one φr⟩
      · rintro ⟨_, rfl, rfl⟩; exact map_one φr
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext q
      simp only [Set.mem_mul, Set.mem_image, S]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul φr a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨φr a, ⟨a, ha, rfl⟩, φr b, ⟨b, hb, rfl⟩, (map_mul φr a b).symm⟩
  have hpow_dist : ∀ (n : ℕ) {h : H}, h ∈ U ^ n → G.dist x₀ (h • x₀) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h hh
      rcases Set.mem_singleton_iff.mp (pow_zero U ▸ hh) with rfl; simp
    | succ n ih =>
      intro h hh
      rcases (pow_succ U n ▸ hh) with ⟨a, ha, b, hb, rfl⟩
      have h1 : G.dist x₀ (a • x₀) ≤ n := ih ha
      have h2 : G.dist (a • x₀) ((a * b) • x₀) ≤ 1 := by
        rw [mul_smul]
        have heq : G.dist (a • x₀) (a • (b • x₀)) = G.dist x₀ (b • x₀) := a.1.dist_eq x₀ (b • x₀)
        rw [heq]; exact hU_dist b hb
      have htri := hconn.dist_triangle (u := x₀) (v := a • x₀) (w := (a * b) • x₀)
      dsimp only at *
      omega
  refine ⟨S, hS_set, fun n ↦ ?_⟩
  choose kz hkz using fun z : V ↦ hpre.exists_smul_eq x₀ z
  let B := G.vertexMetricBall n x₀
  have hBfin : B.Finite := hΔ.finite_vertexMetricBall n x₀
  let P : Set (V × φ.range) := B ×ˢ (φr '' St)
  have hPfin : P.Finite := hBfin.prod hSt_img
  let f : V × φ.range → φ.range := fun p ↦ φr (kz p.1) * p.2
  have hsub : S ^ n ⊆ f '' P := by
    rw [hpow_img n]
    rintro _ ⟨h, hh, rfl⟩
    have hzB : h • x₀ ∈ B := by
      rw [mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ (h • x₀)).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (hpow_dist n hh)
    have hsSt : (kz (h • x₀))⁻¹ * h ∈ St := by
      change ((kz (h • x₀))⁻¹ * h) • x₀ = x₀
      rw [mul_smul, inv_smul_eq_iff, hkz (h • x₀)]
    refine ⟨(h • x₀, φr ((kz (h • x₀))⁻¹ * h)), ⟨hzB, ⟨_, hsSt, rfl⟩⟩, ?_⟩
    dsimp only [f]
    rw [← map_mul, mul_inv_cancel_left]
  have hcard_eq : (φr '' St).ncard = (φ '' St).ncard := by
    have h1 : Subtype.val '' (φr '' St) = φ '' St := by
      ext y
      constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨φr h, ⟨h, hh, rfl⟩, rfl⟩
    rw [← h1, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [Group.cayleyGrowth_def]
  calc (S ^ n).ncard ≤ (f '' P).ncard := Set.ncard_le_ncard hsub (hPfin.image f)
    _ ≤ P.ncard := Set.ncard_image_le hPfin
    _ = B.ncard * (φr '' St).ncard := Set.ncard_prod
    _ = (φ '' St).ncard * B.ncard := by rw [hcard_eq, mul_comm]

/-- Weakly polynomial growth transfer from a vertex-transitive graph `G` to `φ.range` whenever
`φ(MulAction.stabilizer H x₀)` is finite. -/
theorem exists_isFiniteSymmGenSet_weaklyPolynomial_of_finite_stabilizer_image {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hweak : G.HasWeaklyPolynomialVolumeGrowth)
    (x₀ : V) {Q : Type*} [Group Q] (φ : H →* Q)
    (hstab : (φ '' (MulAction.stabilizer H x₀ : Set H)).Finite) :
    ∃ S : Set φ.range, Group.IsFiniteSymmGenSet S ∧ Group.HasWeaklyPolynomialGrowthSet S := by
  obtain ⟨S, hS, hgrowth⟩ :=
    exists_isFiniteSymmGenSet_range_of_finite_stabilizer_image hΔ hconn hpre x₀ φ hstab
  obtain ⟨C, hC, d, u, hu, hu0, hb⟩ := hweak
  let M : ℕ := (φ '' (MulAction.stabilizer H x₀ : Set H)).ncard
  have hMpos : 0 < M := (Set.ncard_pos hstab).mpr ⟨φ 1, ⟨1, one_mem _, rfl⟩⟩
  refine ⟨S, hS, (M : ℝ) * C, mul_pos (Nat.cast_pos.mpr hMpos) hC, (d : ℝ),
    Nat.cast_nonneg d, u, hu, hu0, fun k ↦ ?_⟩
  rw [Real.rpow_natCast]
  have h1 : (Group.cayleyGrowth S (u k) : ℝ) ≤
      (M : ℝ) * ((G.vertexMetricBall (u k) x₀).ncard : ℝ) := by
    exact_mod_cast hgrowth (u k)
  exact h1.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb x₀ k).2 (Nat.cast_nonneg M))

/-- Finite generation of `φ.range` for a homomorphism `φ : H₂ →* Q` defined on a finite-index
subgroup `H₂ ≤ H` that vanishes on `H₂ ∩ stabilizer H x₀` (even when `H` itself is not finitely
generated). -/
theorem fg_range_of_finiteIndex_ker_stabilizer {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (x₀ : V) {H₂ : Subgroup H} [H₂.FiniteIndex] {Q : Type*} [Group Q] (φ : H₂ →* Q)
    (hker : (MulAction.stabilizer H x₀).subgroupOf H₂ ≤ φ.ker) :
    Group.FG φ.range := by
  classical
  obtain ⟨S_step, hSfin, -, -, -, hdecomp⟩ := exists_step_gen_decomp hΔ hconn hpre x₀
  let St : Subgroup H := MulAction.stabilizer H x₀
  let St₂ : Subgroup St := H₂.subgroupOf St
  have hSt₂_fi : St₂.FiniteIndex := inferInstance
  have : Finite (St ⧸ St₂) := Subgroup.finite_quotient_of_finiteIndex
  let reps : Set H := Set.range (fun q : St ⧸ St₂ ↦ ((Quotient.out q : St) : H))
  have hreps_fin : reps.Finite := Set.finite_range _
  let H_fin : Subgroup H := Subgroup.closure (S_step ∪ reps)
  have hH_fin_fg : Group.FG H_fin :=
    (Group.fg_iff_subgroup_fg H_fin).mpr ((Subgroup.fg_iff H_fin).mpr
      ⟨S_step ∪ reps, rfl, hSfin.union hreps_fin⟩)
  let K : Subgroup H_fin := H₂.subgroupOf H_fin
  have hK_fi : K.FiniteIndex := inferInstance
  have hK_fg : Group.FG K := Subgroup.fg_of_index_ne_zero K
  let ι : K →* H₂ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hrange_eq : (φ.comp ι).range = φ.range := by
    refine le_antisymm (fun q hq ↦ by rcases hq with ⟨x, rfl⟩; exact ⟨ι x, rfl⟩) ?_
    rintro q ⟨h, rfl⟩
    obtain ⟨w, hw, s, hs, heq⟩ := hdecomp h.1
    have hw_Hfin : w ∈ H_fin := by
      have hpow : ∀ (k : ℕ) {x : H}, x ∈ S_step ^ k → x ∈ H_fin := by
        intro k
        induction k with
        | zero =>
          intro x hx; rcases Set.mem_singleton_iff.mp (pow_zero S_step ▸ hx) with rfl
          exact one_mem _
        | succ k ih =>
          intro x hx
          rcases (pow_succ S_step k ▸ hx) with ⟨a, ha, b, hb, rfl⟩
          exact mul_mem (ih ha) (Subgroup.subset_closure (Or.inl hb))
      exact hpow _ hw
    let s_st : St := ⟨s, hs⟩
    let q_st : St ⧸ St₂ := QuotientGroup.mk s_st
    let r_st : St := Quotient.out q_st
    have hrel : r_st⁻¹ * s_st ∈ St₂ := QuotientGroup.eq.mp (Quotient.out_eq q_st)
    have hr_Hfin : (r_st : H) ∈ H_fin :=
      Subgroup.subset_closure (Or.inr ⟨q_st, rfl⟩)
    let s₀ : H₂ := ⟨r_st⁻¹.1 * s, hrel⟩
    have hs₀_ker : s₀ ∈ φ.ker := hker (mul_mem (inv_mem r_st.2) hs)
    have hwr_H₂ : w * (r_st : H) ∈ H₂ := by
      have heq2 : w * (r_st : H) = h.1 * s₀.1⁻¹ := by
        have hs_eq : (r_st : H) * s₀.1 = s := by
          change (r_st : H) * ((r_st : H)⁻¹ * s) = s
          rw [mul_inv_cancel_left]
        rw [heq, ← hs_eq, mul_assoc]
        simp
      rw [heq2]
      exact mul_mem h.2 (inv_mem s₀.2)
    let x : K := ⟨⟨w * (r_st : H), mul_mem hw_Hfin hr_Hfin⟩, hwr_H₂⟩
    refine ⟨x, ?_⟩
    have hh_eq : h = ι x * s₀ := Subtype.ext <| by
      change h.1 = (w * (r_st : H)) * ((r_st : H)⁻¹ * s)
      rw [heq, mul_assoc, mul_inv_cancel_left]
    rw [hh_eq, map_mul, MonoidHom.mem_ker.mp hs₀_ker, mul_one]; rfl
  rw [← hrange_eq]
  exact Group.fg_of_surjective (φ.comp ι).rangeRestrict_surjective

end StabilizerFinitenessAndTransfer

section MatrixRealization

variable {V : Type*} {G : SimpleGraph V}

/-- Realization of `rho G H` in a finite basis of `HarmonicQuot G` as a norm-preserving matrix
representation `H →* (Matrix (Fin r) (Fin r) ℝ)ˣ` (`r ≥ 1`) with identical kernel and finite
vertex-stabilizer image. -/
theorem exists_matrix_rep_of_weaklyPolynomial [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) (x₀ : V) :
    ∃ (r : ℕ) (N : (Fin r → ℝ) → ℝ) (ρM : H →* (Matrix (Fin r) (Fin r) ℝ)ˣ),
      1 ≤ r ∧
      (∀ v, 0 ≤ N v) ∧ (∀ v, N v = 0 ↔ v = 0) ∧
      (∀ u v, N (u + v) ≤ N u + N v) ∧ (∀ c v, N (c • v) = |c| * N v) ∧
      (∀ h v, N ((ρM h : Matrix (Fin r) (Fin r) ℝ) *ᵥ v) = N v) ∧
      ρM.ker = (rho G H).ker ∧
      (ρM '' (MulAction.stabilizer H x₀ : Set H)).Finite := by
  have hfin_harm : Module.Finite ℝ (LipschitzHarmonic G) :=
    finite_lipschitzHarmonic_of_weaklyPolynomial hconn hpre hweak
  have hfin_quot : Module.Finite ℝ (HarmonicQuot G) := inferInstance
  obtain ⟨f₀, x₁, x₂, hf₀_ne⟩ :=
    exists_nonconst_lipschitzHarmonic_of_weaklyPolynomial hconn hpre hweak
  have hq0_ne : (Submodule.Quotient.mk f₀ : HarmonicQuot G) ≠ 0 := by
    intro h0
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨c, hc⟩
    exact hf₀_ne ((hc x₁).trans (hc x₂).symm)
  have hnontriv : Nontrivial (HarmonicQuot G) := ⟨⟨Submodule.Quotient.mk f₀, 0, hq0_ne⟩⟩
  let r : ℕ := Module.finrank ℝ (HarmonicQuot G)
  have hr_pos : 1 ≤ r := Nat.succ_le_of_lt Module.finrank_pos
  let b : Module.Basis (Fin r) ℝ (HarmonicQuot G) := Module.finBasis ℝ (HarmonicQuot G)
  let N : (Fin r → ℝ) → ℝ := fun v ↦ quotLipNorm G (b.equivFun.symm v)
  let toMat : (HarmonicQuot G ≃ₗ[ℝ] HarmonicQuot G) →* (Matrix (Fin r) (Fin r) ℝ)ˣ :=
    { toFun := fun e ↦
        { val := LinearMap.toMatrix b b e.toLinearMap
          inv := LinearMap.toMatrix b b e.symm.toLinearMap
          val_inv := by
            rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
            exact LinearMap.toMatrix_id b
          inv_val := by
            rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
            exact LinearMap.toMatrix_id b }
      map_one' := Units.ext (LinearMap.toMatrix_id b)
      map_mul' := fun e₁ e₂ ↦ Units.ext (by
        change LinearMap.toMatrix b b (e₁.toLinearMap.comp e₂.toLinearMap) =
          LinearMap.toMatrix b b e₁.toLinearMap * LinearMap.toMatrix b b e₂.toLinearMap
        exact LinearMap.toMatrix_comp b b b e₁.toLinearMap e₂.toLinearMap) }
  have htoMat_inj : Function.Injective toMat := fun e₁ e₂ hEq ↦ by
    have hmat : LinearMap.toMatrix b b e₁.toLinearMap = LinearMap.toMatrix b b e₂.toLinearMap :=
      congrArg Units.val hEq
    exact LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix b b).injective hmat)
  let ρM : H →* (Matrix (Fin r) (Fin r) ℝ)ˣ := toMat.comp (rho G H)
  have hvt : G.IsVertexTransitive := isVertexTransitive_of_isPretransitive hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  refine ⟨r, N, ρM, hr_pos,
    fun v ↦ quotLipNorm_nonneg (b.equivFun.symm v),
    fun v ↦ by
      rw [show N v = quotLipNorm G (b.equivFun.symm v) from rfl,
        quotLipNorm_eq_zero_iff hconn, map_eq_zero_iff _ b.equivFun.symm.injective],
    fun u v ↦ by
      change quotLipNorm G (b.equivFun.symm (u + v)) ≤ _
      rw [map_add]; exact quotLipNorm_add_le _ _,
    fun c v ↦ by
      change quotLipNorm G (b.equivFun.symm (c • v)) = _
      rw [map_smul]; exact quotLipNorm_smul c _,
    fun h v ↦ ?_,
    ?_,
    ?_⟩
  · have hmul : (ρM h : Matrix (Fin r) (Fin r) ℝ) *ᵥ v =
        b.equivFun (rho G H h (b.equivFun.symm v)) := by
      have h1 := LinearMap.toMatrix_mulVec_repr b b (rho G H h).toLinearMap (b.equivFun.symm v)
      change (ρM h : Matrix (Fin r) (Fin r) ℝ) *ᵥ (b.equivFun (b.equivFun.symm v)) =
        b.equivFun (rho G H h (b.equivFun.symm v)) at h1
      rwa [LinearEquiv.apply_symm_apply] at h1
    change quotLipNorm G (b.equivFun.symm ((ρM h : Matrix (Fin r) (Fin r) ℝ) *ᵥ v)) =
      quotLipNorm G (b.equivFun.symm v)
    rw [hmul, LinearEquiv.symm_apply_apply]
    exact quotLipNorm_rho H h (b.equivFun.symm v)
  · ext h
    simp only [MonoidHom.mem_ker, ρM, MonoidHom.comp_apply]
    exact ⟨fun h1 ↦ htoMat_inj (h1.trans (map_one toMat).symm),
      fun h1 ↦ by rw [h1, map_one]⟩
  · have hfin := finite_rho_stabilizer hΔ hconn H x₀
    have himg : ρM '' (MulAction.stabilizer H x₀ : Set H) =
        toMat '' (rho G H '' (MulAction.stabilizer H x₀ : Set H)) := by
      ext m; simp [ρM]
    rw [himg]
    exact hfin.image toMat

end MatrixRealization

end SimpleGraph
