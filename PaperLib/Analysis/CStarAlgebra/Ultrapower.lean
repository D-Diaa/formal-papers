module

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct

/-!
# Relative Commutants in C*-Algebra Ultrapowers

Given an ultrafilter `U` on an index type `ι` and a unital complex C*-algebra `A`, this module
develops the relative commutant API inside the canonical C*-algebra ultrapower
`CStarAlgebra.CStarUltrapower U A` (`PaperLib.Analysis.CStarModelTheory.CStarUltraproduct`).
It defines the commutant `CStarAlgebra.ultrapowerRelCommutant U A K` of any subset `K`, specializes
to the diagonal relative commutant `CStarAlgebra.ultrapowerCommutant U A`, characterizes lifting
along `CStarUltraproduct.mk`, proves `⋆`-closure, norm-closedness, and pushforward invariance under
surjective unital `⋆`-homomorphisms, and proves surjectivity of the diagonal embedding and
triviality of the relative commutant for `A = ℂ`, under standard Lean axioms.

## Main declarations

- `CStarAlgebra.ultrapowerRelCommutant`, `CStarAlgebra.mem_ultrapowerRelCommutant_iff`,
  `CStarAlgebra.star_mem_ultrapowerRelCommutant`, `CStarAlgebra.isClosed_ultrapowerRelCommutant`:
  the unital complex commutant subalgebra of a subset `K` of `CStarUltrapower U A`, together with
  `⋆`-closure for self-adjoint `K` and norm-closedness.
- `CStarAlgebra.ultrapowerCommutant`, `CStarAlgebra.mem_ultrapowerCommutant_iff`,
  `CStarAlgebra.star_mem_ultrapowerCommutant`, `CStarAlgebra.isClosed_ultrapowerCommutant`,
  `CStarAlgebra.mk_mem_ultrapowerCommutant_iff`: the relative commutant of the diagonal image of
  `A` inside `CStarUltrapower U A` and its sequential commutator characterization.
- `CStarAlgebra.CStarUltrapower.mapStarAlgHom_diag`,
  `CStarAlgebra.mapStarAlgHom_mem_ultrapowerCommutant`: intertwining of diagonal embeddings and
  preservation of relative commutants under surjective unital `⋆`-homomorphisms.
- `CStarAlgebra.CStarUltrapower.diagStarAlgHom_complex_surjective`,
  `CStarAlgebra.ultrapowerCommutant_complex_eq_bot`: surjectivity of the diagonal map and
  triviality of the relative commutant for `A = ℂ`.
-/

public section

open Filter Topology
open scoped CStarAlgebra

namespace CStarAlgebra

section RelativeCommutant

/-- For a subset `K ⊆ CStarUltrapower U A`, the commutant `mathscr{F}_U(K)` of `K` inside the
C*-algebra ultrapower `CStarUltrapower U A` as a unital complex subalgebra. -/
noncomputable def ultrapowerRelCommutant {ι : Type*} (U : Ultrafilter ι)
    (A : Type*) [CStarAlgebra A] (K : Set (CStarUltrapower U A)) :
    Subalgebra ℂ (CStarUltrapower U A) :=
  Subalgebra.centralizer ℂ K

lemma ultrapowerRelCommutant_def {ι : Type*} (U : Ultrafilter ι)
    (A : Type*) [CStarAlgebra A] (K : Set (CStarUltrapower U A)) :
    ultrapowerRelCommutant U A K = Subalgebra.centralizer ℂ K := by
  rfl

/-- Membership in `ultrapowerRelCommutant U A K` is commutation with every element of `K`. -/
@[simp, grind =]
theorem mem_ultrapowerRelCommutant_iff {ι : Type*} {U : Ultrafilter ι}
    {A : Type*} [CStarAlgebra A] {K : Set (CStarUltrapower U A)} {b : CStarUltrapower U A} :
    b ∈ ultrapowerRelCommutant U A K ↔ ∀ k ∈ K, k * b = b * k := by
  rw [ultrapowerRelCommutant_def, Subalgebra.mem_centralizer_iff]

/-- If `K ⊆ CStarUltrapower U A` is self-adjoint (`∀ k ∈ K, star k ∈ K`), then
`ultrapowerRelCommutant U A K` is closed under `star`. -/
theorem star_mem_ultrapowerRelCommutant {ι : Type*} {U : Ultrafilter ι}
    {A : Type*} [CStarAlgebra A] {K : Set (CStarUltrapower U A)} (hK : ∀ k ∈ K, star k ∈ K)
    {b : CStarUltrapower U A} (hb : b ∈ ultrapowerRelCommutant U A K) :
    star b ∈ ultrapowerRelCommutant U A K := by
  rw [mem_ultrapowerRelCommutant_iff] at hb ⊢
  intro k hk
  have hcomm := congrArg star (hb (star k) (hK k hk))
  simpa only [star_mul, star_star] using hcomm.symm

/-- Every relative commutant `ultrapowerRelCommutant U A K` is norm-closed. -/
theorem isClosed_ultrapowerRelCommutant {ι : Type*} (U : Ultrafilter ι)
    (A : Type*) [CStarAlgebra A] (K : Set (CStarUltrapower U A)) :
    IsClosed (ultrapowerRelCommutant U A K : Set (CStarUltrapower U A)) := by
  have heq : (ultrapowerRelCommutant U A K : Set (CStarUltrapower U A)) =
      ⋂ k ∈ K, {b : CStarUltrapower U A | k * b = b * k} := by
    ext b
    simp [mem_ultrapowerRelCommutant_iff]
  rw [heq]
  exact isClosed_biInter fun k _ ↦ isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

/-- The relative commutant `mathscr{F}_U(A)` of the diagonal image of `A` inside its ultrapower
`CStarUltrapower U A`. -/
noncomputable def ultrapowerCommutant {ι : Type*} (U : Ultrafilter ι)
    (A : Type*) [CStarAlgebra A] :
    Subalgebra ℂ (CStarUltrapower U A) :=
  ultrapowerRelCommutant U A (Set.range (CStarUltrapower.diagStarAlgHom U A))

lemma ultrapowerCommutant_def {ι : Type*} (U : Ultrafilter ι) (A : Type*)
    [CStarAlgebra A] :
    ultrapowerCommutant U A =
      ultrapowerRelCommutant U A (Set.range (CStarUltrapower.diagStarAlgHom U A)) := by
  rfl

/-- Membership in `ultrapowerCommutant U A` is commutation with every diagonal element. -/
@[simp, grind =]
theorem mem_ultrapowerCommutant_iff {ι : Type*} {U : Ultrafilter ι}
    {A : Type*} [CStarAlgebra A] {b : CStarUltrapower U A} :
    b ∈ ultrapowerCommutant U A ↔
      ∀ a : A, CStarUltrapower.diagStarAlgHom U A a * b =
        b * CStarUltrapower.diagStarAlgHom U A a := by
  rw [ultrapowerCommutant_def, mem_ultrapowerRelCommutant_iff]
  simp

/-- `ultrapowerCommutant U A` is closed under `star`. -/
theorem star_mem_ultrapowerCommutant {ι : Type*} {U : Ultrafilter ι}
    {A : Type*} [CStarAlgebra A] {b : CStarUltrapower U A} (hb : b ∈ ultrapowerCommutant U A) :
    star b ∈ ultrapowerCommutant U A :=
  star_mem_ultrapowerRelCommutant (by rintro _ ⟨a, rfl⟩; exact ⟨star a, map_star _ a⟩) hb

/-- `ultrapowerCommutant U A` is norm-closed in `CStarUltrapower U A`. -/
theorem isClosed_ultrapowerCommutant {ι : Type*} (U : Ultrafilter ι)
    (A : Type*) [CStarAlgebra A] :
    IsClosed (ultrapowerCommutant U A : Set (CStarUltrapower U A)) :=
  isClosed_ultrapowerRelCommutant U A _

/-- A bounded family `x : CStarLpProduct (fun _ : ι ↦ A)` represents an element of
`ultrapowerCommutant U A` if and only if `‖x i * a - a * x i‖ → 0` along `U` for every
`a : A`. -/
theorem mk_mem_ultrapowerCommutant_iff {ι : Type*} {U : Ultrafilter ι}
    {A : Type*} [CStarAlgebra A] {x : CStarLpProduct (fun _ : ι ↦ A)} :
    CStarUltraproduct.mk U x ∈ ultrapowerCommutant U A ↔
      ∀ a : A, Tendsto (fun i : ι ↦ ‖x i * a - a * x i‖) (U : Filter ι) (𝓝 0) := by
  rw [mem_ultrapowerCommutant_iff]
  refine forall_congr' fun a ↦ ?_
  rw [CStarUltrapower.diagStarAlgHom_apply, ← CStarUltraproduct.mk_mul,
    ← CStarUltraproduct.mk_mul, eq_comm, CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
  refine tendsto_congr (fun i ↦ ?_)
  rw [CStarLpProduct.sub_apply, CStarLpProduct.mul_apply, CStarLpProduct.mul_apply,
    CStarLpProduct.diagStarAlgHom_apply]

end RelativeCommutant

section FunctorialityAndComplex

/-- Induced ultrapower morphisms intertwine diagonal embeddings: for any unital `⋆`-homomorphism
`φ : A →⋆ₐ[ℂ] B`, `mapStarAlgHom U (fun _ ↦ φ)` sends `diagStarAlgHom U A a` to
`diagStarAlgHom U B (φ a)`. -/
theorem CStarUltrapower.mapStarAlgHom_diag {ι : Type*} (U : Ultrafilter ι) {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) (a : A) :
    CStarUltraproduct.mapStarAlgHom U (fun _ : ι ↦ φ) (CStarUltrapower.diagStarAlgHom U A a) =
      CStarUltrapower.diagStarAlgHom U B (φ a) := by
  rw [CStarUltrapower.diagStarAlgHom_apply, CStarUltraproduct.mapStarAlgHom_mk,
    CStarUltrapower.diagStarAlgHom_apply]
  congr 1

/-- Surjective unital `⋆`-homomorphisms map the relative commutant `ultrapowerCommutant U A` into
`ultrapowerCommutant U B`. -/
theorem mapStarAlgHom_mem_ultrapowerCommutant {ι : Type*} {U : Ultrafilter ι} {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Surjective φ)
    {z : CStarUltrapower U A} (hz : z ∈ ultrapowerCommutant U A) :
    CStarUltraproduct.mapStarAlgHom U (fun _ : ι ↦ φ) z ∈ ultrapowerCommutant U B := by
  rw [mem_ultrapowerCommutant_iff] at hz ⊢
  intro b
  obtain ⟨a, rfl⟩ := hφ b
  rw [← CStarUltrapower.mapStarAlgHom_diag, ← map_mul, hz a, map_mul]

/-- For `A = ℂ`, the diagonal embedding `CStarUltrapower.diagStarAlgHom U ℂ` is surjective. -/
theorem CStarUltrapower.diagStarAlgHom_complex_surjective {ι : Type*} (U : Ultrafilter ι) :
    Function.Surjective (CStarUltrapower.diagStarAlgHom U ℂ) := by
  intro q
  obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective U q
  have hmem : (fun i : ι ↦ x i) ⁻¹' Metric.closedBall (0 : ℂ) ‖x‖ ∈ (U : Filter ι) :=
    Filter.Eventually.of_forall fun i ↦ by
      change x i ∈ Metric.closedBall (0 : ℂ) ‖x‖
      rw [Metric.mem_closedBall, dist_zero_right]
      exact CStarLpProduct.norm_apply_le x i
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds'
    (U.map fun i ↦ x i) hmem
  refine ⟨c, ?_⟩
  rw [CStarUltrapower.diagStarAlgHom_apply, CStarUltraproduct.mk_eq_iff,
    ultralimitNorm_eq_iff_tendsto]
  have htend : Tendsto (fun i : ι ↦ dist (x i) c) (U : Filter ι) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hc
  refine htend.congr fun i ↦ ?_
  rw [CStarLpProduct.sub_apply, CStarLpProduct.diagStarAlgHom_apply, dist_eq_norm, norm_sub_rev]

/-- For `A = ℂ`, the relative commutant `ultrapowerCommutant U ℂ` equals the scalar subalgebra
`⊥`. -/
theorem ultrapowerCommutant_complex_eq_bot {ι : Type*} (U : Ultrafilter ι) :
    ultrapowerCommutant U ℂ = ⊥ := by
  ext q
  rw [Algebra.mem_bot, Set.mem_range]
  refine ⟨fun _ ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := CStarUltrapower.diagStarAlgHom_complex_surjective U q
    refine ⟨c, ?_⟩
    rw [← (CStarUltrapower.diagStarAlgHom U ℂ).commutes c]
    rfl
  · rcases hq with ⟨c, rfl⟩
    rw [mem_ultrapowerCommutant_iff]
    intro a
    exact (Algebra.commutes c (CStarUltrapower.diagStarAlgHom U ℂ a)).symm

end FunctorialityAndComplex

end CStarAlgebra
