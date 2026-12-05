module

public import PaperLib.Combinatorics.Graph.Serre.ArtinIhara
public import PaperLib.Combinatorics.Graph.Serre.MatrixTree
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Hashimoto's Derivative Formula, Stark–Terras Artin Formalism, and Graph Class Number Formula

For finite Serre multigraphs (`TauCeti.SerreGraph`) permitting undirected loops and parallel edges,
this module establishes under standard Lean axioms:
1. **Hashimoto's derivative formula** (`derivative_iharaPoly_eval_one`) over any commutative ring
   `R`: `(Z.iharaPoly R).derivative.eval 1 = -2 * (Z.eulerChar : R) * (Z.spanningTreeCount : R)`.
2. **Stark–Terras Artin formalism** over any algebraically closed characteristic-zero field `K`
   (`gainIharaPoly_derivedGraph`, `iharaPoly_derivedGraph`, `gainIharaPoly_derivedGraph_gain`,
   `Hom.IsGaloisCover.iharaPoly_eq_prod_artinIharaPoly`,
   `Hom.IsGaloisCover.iharaPoly_eq_iharaPoly_mul_prod_erase_one`, and
   `Hom.IsGaloisCover.iharaZetaSeries_eq_prod_artinIharaLSeries`).
3. **Abelian-cover spanning-tree class number formula**
   (`Hom.IsGaloisCover.card_deckSubgroup_mul_spanningTreeCount`) together with concrete multigraph
   bouquet and signed double-cover benchmarks.
-/

public section
open scoped BigOperators Matrix
universe u v w x z

namespace TauCeti.SerreGraph

/-! ### 1. Jacobi's Polynomial-Matrix Identity and Hashimoto's Derivative Formula -/

section HashimotoDerivative

private theorem derivative_det_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] (N : Matrix ι ι (Polynomial R)) (a : R) :
    (Matrix.det N).derivative.eval a =
      Matrix.trace ((N.map (Polynomial.eval a)).adjugate *
        N.map (fun p ↦ p.derivative.eval a)) := by
  let A : Matrix ι ι R := N.map (Polynomial.eval a)
  let B : Matrix ι ι R := N.map (fun p ↦ p.derivative.eval a)
  rw [Matrix.det_apply, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  have hterm (σ : Equiv.Perm ι) :
      (Equiv.Perm.sign σ • ∏ j : ι, N (σ j) j).derivative.eval a =
        ∑ k : ι, Equiv.Perm.sign σ •
          (B (σ k) k * ∏ j ∈ Finset.univ.erase k, A (σ j) j) := by
    change Polynomial.evalRingHom a _ = _
    rw [Units.smul_def, map_zsmul, map_zsmul, Polynomial.coe_evalRingHom,
      Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Units.smul_def, Polynomial.eval_mul, Polynomial.eval_prod, mul_comm]; rfl
  simp_rw [hterm]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : ∑ σ : Equiv.Perm ι,
        Equiv.Perm.sign σ • (B (σ k) k * ∏ j ∈ Finset.univ.erase k, A (σ j) j) =
      (A.updateCol k (fun r ↦ B r k)).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self]
    congr 1
    exact (Finset.prod_congr rfl fun j hj ↦
      Matrix.updateCol_ne (Finset.ne_of_mem_erase hj) ..).symm
  rw [hcol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]; rfl

/-- **Hashimoto's derivative formula** for finite Serre multigraphs over any commutative ring `R`:
`h'_Z(1) = -2 χ(Z) κ(Z)`. -/
theorem derivative_iharaPoly_eval_one (Z : SerreGraph.{u, v}) [Fintype Z.V] [DecidableEq Z.V]
    [Finite Z.E] (R : Type*) [CommRing R] :
    (Z.iharaPoly R).derivative.eval 1 =
      -2 * (Z.eulerChar : R) * (Z.spanningTreeCount : R) := by
  classical
  let _ : Fintype Z.E := Fintype.ofFinite Z.E
  rw [iharaPoly_def, derivative_det_eval]
  let N : Matrix Z.V Z.V (Polynomial R) := (1 : Matrix Z.V Z.V (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (Z.adjacencyMatrix R).map Polynomial.C +
    ((Polynomial.X : Polynomial R) ^ 2) • (Z.degreeMatrix R - 1).map Polynomial.C
  have hA : N.map (Polynomial.eval 1) = Z.combLaplacianMatrix R := by
    ext u v : 1; rw [Z.combLaplacianMatrix_def]; dsimp only [N]
    by_cases huv : u = v <;> simp [Matrix.map_apply, huv]; ring
  have hB (v u : Z.V) : N.map (fun p ↦ p.derivative.eval 1) v u =
      -Z.adjacencyMatrix R v u + 2 * (Z.degreeMatrix R v u - (1 : Matrix Z.V Z.V R) v u) := by
    dsimp only [N]
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hvu : v = u
    · subst hvu; simp [Matrix.one_apply_eq]; ring
    · simp [Matrix.one_apply_ne hvu]; ring
  have hrow (v : Z.V) : ∑ u : Z.V, N.map (fun p ↦ p.derivative.eval 1) v u =
      (Nat.card {e : Z.E // Z.src e = v} : R) - 2 := by
    simp_rw [hB v]
    have hadj : ∑ u : Z.V, Z.adjacencyMatrix R v u = (Nat.card {e : Z.E // Z.src e = v} : R) := by
      simp_rw [Z.adjacencyMatrix_apply, ← Nat.cast_sum, Z.sum_dartCountBetween_eq_card_outDarts v]
    have hdeg : ∑ u : Z.V, Z.degreeMatrix R v u = (Nat.card {e : Z.E // Z.src e = v} : R) := by
      rw [Finset.sum_eq_single v (fun u _ huv ↦ Z.degreeMatrix_apply_of_ne R huv.symm)
        (fun h ↦ (h (Finset.mem_univ v)).elim), Z.degreeMatrix_apply_same]
    have hone : ∑ u : Z.V, (1 : Matrix Z.V Z.V R) v u = 1 := by simp [Matrix.one_apply]
    have hlin : ∑ u : Z.V, (-Z.adjacencyMatrix R v u +
          2 * (Z.degreeMatrix R v u - (1 : Matrix Z.V Z.V R) v u)) =
        -(∑ u : Z.V, Z.adjacencyMatrix R v u) +
          2 * ((∑ u : Z.V, Z.degreeMatrix R v u) - ∑ u : Z.V, (1 : Matrix Z.V Z.V R) v u) := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin, hadj, hdeg, hone]; ring
  have hdarts : ∑ v : Z.V, Nat.card {e : Z.E // Z.src e = v} = 2 * Nat.card Z.Edge := by
    have hsig : ∑ v : Z.V, Fintype.card {e : Z.E // Z.src e = v} = Fintype.card Z.E := by
      rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv Z.src)
    rw [Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card, hsig,
      ← Nat.card_eq_fintype_card, Z.two_mul_card_edge]
  change Matrix.trace ((N.map (Polynomial.eval 1)).adjugate *
    N.map (fun p ↦ p.derivative.eval 1)) = _
  rw [hA, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply,
    Z.adjugate_combLaplacianMatrix_eq_spanningTreeCount R]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hdarts, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Z.eulerChar_def]
  push_cast; ring

/-- When a finite Serre graph `Z` is disconnected, `(Z.iharaPoly R).derivative.eval 1 = 0`. -/
theorem derivative_iharaPoly_eval_one_of_not_connected {Z : SerreGraph.{u, v}} [Fintype Z.V]
    [DecidableEq Z.V] [Finite Z.E] (hZ : ¬ Z.Connected) (R : Type*) [CommRing R] :
    (Z.iharaPoly R).derivative.eval 1 = 0 := by
  rw [Z.derivative_iharaPoly_eval_one R, Z.spanningTreeCount_eq_zero_of_not_connected hZ,
    Nat.cast_zero, mul_zero]

end HashimotoDerivative

/-! ### 2. Stark–Terras Artin Formalism via Abelian Fourier Conjugation -/

section ArtinFormalism
variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

/-- Scoped `Fintype` instance on the vertex set `G × X.V` of `X.derivedGraph β hβ`. -/
noncomputable scoped instance instFintypeDerivedGraphV {G : Type z} [Group G] [Fintype G]
    (X : SerreGraph.{w, x}) [Fintype X.V] {β : X.E → G} (hβ : X.IsGainAssignment β) :
    Fintype (X.derivedGraph β hβ).V :=
  inferInstanceAs (Fintype (G × X.V))

/-- Scoped `DecidableEq` instance on the vertex set `G × X.V` of `X.derivedGraph β hβ`. -/
scoped instance instDecidableEqDerivedGraphV {G : Type z} [Group G] [DecidableEq G]
    (X : SerreGraph.{w, x}) [DecidableEq X.V] {β : X.E → G} (hβ : X.IsGainAssignment β) :
    DecidableEq (X.derivedGraph β hβ).V :=
  inferInstanceAs (DecidableEq (G × X.V))

private theorem gainIharaPoly_eq_det_gainIharaMatrix (X : SerreGraph.{w, x}) [Fintype X.V]
    [DecidableEq X.V] {R : Type*} [CommRing R] (ω : X.E → R) :
    X.gainIharaPoly ω = (X.gainIharaMatrix ω).det := by
  rw [gainIharaPoly_def, gainIharaMatrix_def]

private theorem sum_apply_monoidHom_eq_ite {G : Type*} [Group G] [Fintype G] {K : Type*} [Field K]
    (χ : G →* Kˣ) [Decidable (χ = 1)] :
    ∑ g : G, (χ g : K) = if χ = 1 then (Fintype.card G : K) else 0 := by
  split_ifs with hχ
  · subst hχ; simp
  · refine sum_hom_units_eq_zero ((Units.coeHom K).comp χ) fun h ↦ hχ ?_
    ext g; simpa using DFunLike.congr_fun h g

private theorem hasEnoughRootsOfUnity_exponent (G : Type*) [Group G] [Finite G] (K : Type*)
    [Field K] [IsAlgClosed K] [CharZero K] : HasEnoughRootsOfUnity K (Monoid.exponent G) := by
  have : NeZero ((Monoid.exponent G : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact inferInstance

private theorem card_monoidHom_eq_card (G : Type*) [CommGroup G] [Fintype G] (K : Type*)
    [Field K] [IsAlgClosed K] [CharZero K] : Fintype.card (G →* Kˣ) = Fintype.card G := by
  have := hasEnoughRootsOfUnity_exponent G K
  simpa [Nat.card_eq_fintype_card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K

/-- **Stark–Terras Artin formalism for gain-derived Serre covers**: for any finite abelian group
`G`, gain assignment `β : X.E → G`, algebraically closed characteristic-zero field `K`, and base
dart weight `ϖ : X.E → K`, the gain-weighted Ihara polynomial of `X.derivedGraph β hβ` factors over
all characters `ψ : G →* Kˣ`. -/
theorem gainIharaPoly_derivedGraph {G : Type z} [CommGroup G] [Fintype G] [DecidableEq G]
    (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] [Finite X.E]
    {β : X.E → G} (hβ : X.IsGainAssignment β) {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (ϖ : X.E → K) :
    (X.derivedGraph β hβ).gainIharaPoly (fun ge ↦ ϖ ge.2) =
      ∏ ψ : G →* Kˣ, X.gainIharaPoly (fun e ↦ (ψ (β e) : K) * ϖ e) := by
  classical
  let _ : Fintype X.E := Fintype.ofFinite X.E
  let ωY : (X.derivedGraph β hβ).E → K := fun ge ↦ ϖ ge.2
  let AY : Matrix (G × X.V) (G × X.V) K := (X.derivedGraph β hβ).gainTwistedAdjMatrix ωY
  let DY : Matrix (G × X.V) (G × X.V) K := (X.derivedGraph β hβ).degreeMatrix K - 1
  let nG : K := (Fintype.card G : K)
  have hnG : nG ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F : Matrix (X.V × (G →* Kˣ)) (G × X.V) K :=
    Matrix.of fun ⟨u, ψ⟩ ⟨g, v⟩ ↦ if u = v then (((ψ g)⁻¹ : Kˣ) : K) else 0
  let Finv : Matrix (G × X.V) (X.V × (G →* Kˣ)) K :=
    Matrix.of fun ⟨g, u⟩ ⟨v, ψ⟩ ↦ if u = v then nG⁻¹ * (ψ g : K) else 0
  have hconj (B : (G →* Kˣ) → Matrix X.V X.V K) (M : Matrix (G × X.V) (G × X.V) K)
      (hM : ∀ (g : G) (x v : X.V) (ψ : G →* Kˣ),
        (M * Finv) (g, x) (v, ψ) = nG⁻¹ * (ψ g : K) * B ψ x v) :
      F * M * Finv = Matrix.blockDiagonal B := by
    rw [Matrix.mul_assoc]; ext ⟨u, ψ₁⟩ ⟨v, ψ₂⟩ : 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    have hinner (x : X.V) : ∑ g : G, F (u, ψ₁) (g, x) * (M * Finv) (g, x) (v, ψ₂) =
        if u = x then (if ψ₁ = ψ₂ then B ψ₂ u v else 0) else 0 := by
      by_cases hux : u = x
      · subst hux; simp only [F, Matrix.of_apply, ↓reduceIte, hM]
        have hsum : ∑ g : G, (((ψ₁ g)⁻¹ : Kˣ) : K) * (nG⁻¹ * (ψ₂ g : K) * B ψ₂ u v) =
            nG⁻¹ * (∑ g : G, (((ψ₁⁻¹ * ψ₂) g : Kˣ) : K)) * B ψ₂ u v := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]; ring
        rw [hsum, sum_apply_monoidHom_eq_ite (ψ₁⁻¹ * ψ₂)]
        split_ifs with h1 h2 h2
        · dsimp only [nG]; rw [inv_mul_cancel₀ hnG, one_mul]
        · exact (h2 (inv_mul_eq_one.mp h1)).elim
        · subst h2; exact (h1 (inv_mul_cancel ψ₁)).elim
        · simp
      · simp [F, hux]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.blockDiagonal_apply]
    split_ifs with hψ
    · subst hψ; rfl
    · rfl
  have hFF : F * Finv = 1 := by
    have h1 := hconj (fun _ ↦ 1) 1 fun g x v ψ ↦ by
      rw [Matrix.one_mul]; dsimp only [Finv, Matrix.of_apply]
      by_cases hxv : x = v <;> simp [hxv, Matrix.one_apply]
    rw [Matrix.mul_one] at h1; rw [h1]; ext ⟨u, ψ₁⟩ ⟨v, ψ₂⟩ : 1
    by_cases hψ : ψ₁ = ψ₂ <;> by_cases huv : u = v <;>
      simp [Matrix.blockDiagonal_apply, Matrix.one_apply, hψ, huv]
  have hAY_Finv (g₁ : G) (x v : X.V) (ψ : G →* Kˣ) :
      (AY * Finv) (g₁, x) (v, ψ) =
        nG⁻¹ * (ψ g₁ : K) * X.gainTwistedAdjMatrix (fun e ↦ (ψ (β e) : K) * ϖ e) x v := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow (g₂ : G) : ∑ y : X.V, AY (g₁, x) (g₂, y) * Finv (g₂, y) (v, ψ) =
        AY (g₁, x) (g₂, v) * (nG⁻¹ * (ψ g₂ : K)) := by
      rw [Finset.sum_eq_single v]
      · simp [Finv]
      · exact fun y _ hyv ↦ by simp [Finv, hyv]
      · exact fun h ↦ (h (Finset.mem_univ v)).elim
    simp_rw [hrow]
    let _ : Fintype (X.derivedGraph β hβ).E := inferInstanceAs (Fintype (G × X.E))
    have hentry (g₂ : G) : AY (g₁, x) (g₂, v) =
        ∑ e : X.E, if (X.src e = x ∧ X.tgt e = v) ∧ g₂ = g₁ * β e then ϖ e else 0 := by
      change (X.derivedGraph β hβ).gainTwistedAdjMatrix ωY (g₁, x) (g₂, v) = _
      rw [(X.derivedGraph β hβ).gainTwistedAdjMatrix_apply_filter]
      change ∑ ge : G × X.E, _ = _
      rw [Fintype.sum_prod_type]
      have hg₀ (g₀ : G) : (∑ e : X.E, if (X.derivedGraph β hβ).src (g₀, e) = (g₁, x) ∧
            (X.derivedGraph β hβ).tgt (g₀, e) = (g₂, v) then ωY (g₀, e) else 0) =
          if g₀ = g₁ then ∑ e : X.E,
            if (X.src e = x ∧ X.tgt e = v) ∧ g₂ = g₁ * β e then ϖ e else 0 else 0 := by
        by_cases hg : g₀ = g₁
        · subst g₀; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hcond : ((X.derivedGraph β hβ).src (g₁, e) = (g₁, x) ∧
              (X.derivedGraph β hβ).tgt (g₁, e) = (g₂, v)) ↔
              (X.src e = x ∧ X.tgt e = v) ∧ g₂ = g₁ * β e := by
            rw [X.derivedGraph_src, X.derivedGraph_tgt]
            exact ⟨fun ⟨hs, ht⟩ ↦ ⟨⟨congrArg Prod.snd hs, congrArg Prod.snd ht⟩,
                (congrArg Prod.fst ht).symm⟩,
              fun ⟨⟨hs, ht⟩, hb⟩ ↦ ⟨Prod.ext rfl hs, Prod.ext hb.symm ht⟩⟩
          split_ifs with hL hR hR
          · rfl
          · exact (hR (hcond.mp hL)).elim
          · exact (hL (hcond.mpr hR)).elim
          · rfl
        · simp only [hg, ↓reduceIte]; refine Finset.sum_eq_zero fun e _ ↦ ?_
          rw [ite_eq_right_iff]; rintro ⟨hs, _⟩
          exact (hg (congrArg Prod.fst hs)).elim
      simp_rw [hg₀]; simp
    simp_rw [hentry, Finset.sum_mul]
    rw [Finset.sum_comm, X.gainTwistedAdjMatrix_apply_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hst : X.src e = x ∧ X.tgt e = v
    · simp only [hst, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (g₁ * β e) (fun g₂ _ hg₂ ↦ by simp [hg₂])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, map_mul, Units.val_mul]; ring
    · simp [hst]
  have hDY_Finv (g₁ : G) (x v : X.V) (ψ : G →* Kˣ) :
      (DY * Finv) (g₁, x) (v, ψ) = nG⁻¹ * (ψ g₁ : K) * (X.degreeMatrix K - 1) x v := by
    have hdeg_eq (g : G) (u : X.V) :
        (X.derivedGraph β hβ).degreeMatrix K (g, u) (g, u) = X.degreeMatrix K u u := by
      rw [(X.derivedGraph β hβ).degreeMatrix_apply_same, X.degreeMatrix_apply_same]
      exact congrArg Nat.cast ((X.isCover_derivedProj hβ).valency_eq (g, u))
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single g₁]
    · rw [Finset.sum_eq_single x]
      · by_cases hxv : x = v
        · subst hxv; dsimp only [DY]; rw [Matrix.sub_apply, hdeg_eq g₁ x, Matrix.sub_apply]
          simp [Finv]; ring
        · dsimp only [DY]; simp [Finv, hxv, X.degreeMatrix_apply_of_ne K hxv]
      · intro y _ hyx
        have hne : ((g₁, x) : (X.derivedGraph β hβ).V) ≠ (g₁, y) :=
          fun h ↦ hyx (Prod.ext_iff.mp h).2.symm
        dsimp only [DY]
        simp [(X.derivedGraph β hβ).degreeMatrix_apply_of_ne K hne, Matrix.one_apply_ne hne]
      · exact fun h ↦ (h (Finset.mem_univ x)).elim
    · intro g₂ _ hg₂; refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : ((g₁, x) : (X.derivedGraph β hβ).V) ≠ (g₂, y) :=
        fun h ↦ hg₂ (Prod.ext_iff.mp h).1.symm
      dsimp only [DY]
      simp [(X.derivedGraph β hβ).degreeMatrix_apply_of_ne K hne, Matrix.one_apply_ne hne]
    · exact fun h ↦ (h (Finset.mem_univ g₁)).elim
  have hA_conj := hconj (fun ψ ↦ X.gainTwistedAdjMatrix (fun e ↦ (ψ (β e) : K) * ϖ e)) AY hAY_Finv
  have hD_conj := hconj (fun _ ↦ X.degreeMatrix K - 1) DY hDY_Finv
  have hcard : Fintype.card (G × X.V) = Fintype.card (X.V × (G →* Kˣ)) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_monoidHom_eq_card G K, mul_comm]
  let eqv : (G × X.V) ≃ (X.V × (G →* Kˣ)) := Fintype.equivOfCardEq hcard
  let φM := (Polynomial.C : K →+* Polynomial K).mapMatrix (m := X.V × (G →* Kˣ))
  let F₀ : Matrix (X.V × (G →* Kˣ)) (X.V × (G →* Kˣ)) K := F.submatrix id eqv.symm
  let G₀ : Matrix (X.V × (G →* Kˣ)) (X.V × (G →* Kˣ)) K := Finv.submatrix eqv.symm id
  let A₀ : Matrix (X.V × (G →* Kˣ)) (X.V × (G →* Kˣ)) K := AY.submatrix eqv.symm eqv.symm
  let D₀ : Matrix (X.V × (G →* Kˣ)) (X.V × (G →* Kˣ)) K := DY.submatrix eqv.symm eqv.symm
  have hFG₀ : F₀ * G₀ = 1 := by
    change F.submatrix id eqv.symm * Finv.submatrix eqv.symm id = 1
    rw [Matrix.submatrix_mul_equiv]; exact hFF
  have hFA₀G : F₀ * A₀ * G₀ =
      Matrix.blockDiagonal (fun ψ ↦ X.gainTwistedAdjMatrix (fun e ↦ (ψ (β e) : K) * ϖ e)) := by
    change F.submatrix id eqv.symm * AY.submatrix eqv.symm eqv.symm * Finv.submatrix eqv.symm id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; exact hA_conj
  have hFD₀G : F₀ * D₀ * G₀ = Matrix.blockDiagonal (fun _ ↦ X.degreeMatrix K - 1) := by
    change F.submatrix id eqv.symm * DY.submatrix eqv.symm eqv.symm * Finv.submatrix eqv.symm id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; exact hD_conj
  let P := φM F₀; let Q := φM G₀
  let MY : Matrix (G × X.V) (G × X.V) (Polynomial K) := (X.derivedGraph β hβ).gainIharaMatrix ωY
  let N : Matrix (X.V × (G →* Kˣ)) (X.V × (G →* Kˣ)) (Polynomial K) :=
    MY.submatrix eqv.symm eqv.symm
  have hPQ : P * Q = 1 := by rw [← map_mul, hFG₀, map_one]
  have hPNQ : P * N * Q =
      Matrix.blockDiagonal (fun ψ : G →* Kˣ ↦
        X.gainIharaMatrix (fun e ↦ (ψ (β e) : K) * ϖ e)) := by
    have hN : N = 1 - (Polynomial.X : Polynomial K) • φM A₀ +
        ((Polynomial.X : Polynomial K) ^ 2) • φM D₀ := by
      ext p₁ p₂ : 1
      change (X.derivedGraph β hβ).gainIharaMatrix ωY (eqv.symm p₁) (eqv.symm p₂) = _
      rw [(X.derivedGraph β hβ).gainIharaMatrix_apply]
      simp [φM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.one_apply, eqv.symm.injective.eq_iff, A₀, D₀, AY, DY]
    have hPAQ : P * φM A₀ * Q =
        φM (Matrix.blockDiagonal (fun ψ ↦
          X.gainTwistedAdjMatrix (fun e ↦ (ψ (β e) : K) * ϖ e))) := by
      rw [← map_mul, ← map_mul, hFA₀G]
    have hPDQ : P * φM D₀ * Q =
        φM (Matrix.blockDiagonal (fun _ ↦ X.degreeMatrix K - 1)) := by
      rw [← map_mul, ← map_mul, hFD₀G]
    rw [hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hPAQ, hPDQ]
    ext ⟨u, ψ₁⟩ ⟨v, ψ₂⟩ : 1
    by_cases hψ : ψ₁ = ψ₂
    · subst hψ; simp [gainIharaMatrix_apply, φM, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.blockDiagonal_apply, Matrix.one_apply]
    · simp [φM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.blockDiagonal_apply, hψ]
  have hdetN : N.det = (X.derivedGraph β hβ).gainIharaPoly ωY := by
    rw [gainIharaPoly_eq_det_gainIharaMatrix, ← Matrix.det_reindex_self eqv MY]
    simp [N, MY, Matrix.reindex_apply]
  calc (X.derivedGraph β hβ).gainIharaPoly ωY = N.det := hdetN.symm
    _ = (P * Q).det * N.det := by rw [hPQ, Matrix.det_one, one_mul]
    _ = (P * N * Q).det := by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
    _ = ∏ ψ : G →* Kˣ, X.gainIharaPoly (fun e ↦ (ψ (β e) : K) * ϖ e) := by
        rw [hPNQ, Matrix.det_blockDiagonal]
        exact Finset.prod_congr rfl fun ψ _ ↦ (gainIharaPoly_eq_det_gainIharaMatrix _ _).symm

/-- Untwisted Artin decomposition for a gain-derived cover `X.derivedGraph β hβ` over an
algebraically closed characteristic-zero field `K`. -/
theorem iharaPoly_derivedGraph {G : Type z} [CommGroup G] [Fintype G] [DecidableEq G]
    (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] [Finite X.E]
    {β : X.E → G} (hβ : X.IsGainAssignment β) (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] :
    (X.derivedGraph β hβ).iharaPoly K =
      ∏ ψ : G →* Kˣ, X.gainIharaPoly (fun e ↦ (ψ (β e) : K)) := by
  have h := X.gainIharaPoly_derivedGraph hβ (fun _ ↦ (1 : K))
  simpa [(X.derivedGraph β hβ).gainIharaPoly_one K] using h

/-- **Twisted / product-group Artin decomposition**: for a finite abelian group `G`, monoid `Γ`,
gain assignment `hβ : X.IsGainAssignment β`, dart map `α : X.E → Γ`, and character `ϕ : Γ →* Kˣ`,
the `ϕ`-twisted Ihara polynomial of `X.derivedGraph β hβ` along `α ∘ (X.derivedProj hβ).mapE`
factors over all `ψ : G →* Kˣ`. -/
theorem gainIharaPoly_derivedGraph_gain {G : Type z} {Γ : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Monoid Γ] (X : SerreGraph.{w, x}) [Fintype X.V] [DecidableEq X.V] [Finite X.E]
    {β : X.E → G} (hβ : X.IsGainAssignment β) (α : X.E → Γ) {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (ϕ : Γ →* Kˣ) :
    (X.derivedGraph β hβ).gainIharaPoly
      (fun e ↦ (ϕ ((α ∘ (X.derivedProj hβ).mapE) e) : K)) =
      ∏ ψ : G →* Kˣ, X.gainIharaPoly (fun e ↦ ((ψ (β e) * ϕ (α e) : Kˣ) : K)) := by
  simpa [Units.val_mul] using X.gainIharaPoly_derivedGraph hβ (fun e ↦ (ϕ (α e) : K))

/-- **Stark–Terras Artin decomposition of the Ihara polynomial** for any finite abelian Galois
cover `f : Y.Hom X` over an algebraically closed characteristic-zero field `K`. -/
theorem Hom.IsGaloisCover.iharaPoly_eq_prod_artinIharaPoly {f : Y.Hom X} (hf : f.IsGaloisCover)
    [IsMulCommutative f.deckSubgroup] [Fintype Y.V] [DecidableEq Y.V] [Finite Y.E]
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] (K : Type*) [Field K]
    [IsAlgClosed K] [CharZero K] :
    Y.iharaPoly K = ∏ ψ : f.deckSubgroup →* Kˣ, hf.artinIharaPoly ψ := by
  classical
  let _ : CommGroup f.deckSubgroup :=
    { (inferInstance : Group f.deckSubgroup) with mul_comm := IsMulCommutative.is_comm.comm }
  have : Finite X.E := Finite.of_surjective f.mapE hf.isCover.mapE_surjective
  obtain ⟨hβ, φ, hcomp, hdeck, _⟩ := hf.exists_derivedGraph_iso.choose_spec
  rw [← φ.iharaPoly_eq K, X.iharaPoly_derivedGraph hβ K]
  exact Finset.prod_congr rfl fun ψ _ ↦
    (hf.artinIharaPoly_eq_gainIharaPoly_of_derivedIso hβ φ hcomp hdeck ψ).symm

/-- Splitting off the trivial character `ψ = 1` in the abelian Artin decomposition of
`Y.iharaPoly K`. -/
theorem Hom.IsGaloisCover.iharaPoly_eq_iharaPoly_mul_prod_erase_one {f : Y.Hom X}
    (hf : f.IsGaloisCover) [IsMulCommutative f.deckSubgroup] [Fintype Y.V] [DecidableEq Y.V]
    [Finite Y.E] [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] (K : Type*) [Field K]
    [IsAlgClosed K] [CharZero K] [DecidableEq (f.deckSubgroup →* Kˣ)] :
    Y.iharaPoly K = X.iharaPoly K * ∏ ψ ∈ Finset.univ.erase 1, hf.artinIharaPoly ψ := by
  rw [hf.iharaPoly_eq_prod_artinIharaPoly K,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1), hf.artinIharaPoly_one K]

/-- **Artin formalism for formal Ihara zeta and Artin–Ihara L-series** in `(PowerSeries K)ˣ` for any
finite abelian Galois cover `f : Y.Hom X`. -/
theorem Hom.IsGaloisCover.iharaZetaSeries_eq_prod_artinIharaLSeries {f : Y.Hom X}
    (hf : f.IsGaloisCover) [IsMulCommutative f.deckSubgroup] [Finite Y.V] [Finite Y.E]
    [Finite X.V] [Finite X.E] [Finite f.deckSubgroup] (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] :
    Y.iharaZetaSeries K = ∏ ψ : f.deckSubgroup →* Kˣ, hf.artinIharaLSeries ψ := by
  classical
  let _ : Fintype Y.V := Fintype.ofFinite Y.V
  let _ : Fintype X.V := Fintype.ofFinite X.V
  let _ : Fintype f.deckSubgroup := Fintype.ofFinite f.deckSubgroup
  let _ : CommGroup f.deckSubgroup :=
    { (inferInstance : Group f.deckSubgroup) with mul_comm := IsMulCommutative.is_comm.comm }
  refine inv_injective (Units.ext ?_)
  have hvp : (((∏ ψ : f.deckSubgroup →* Kˣ, (hf.artinIharaLSeries ψ)⁻¹) : (PowerSeries K)ˣ) :
      PowerSeries K) = ∏ ψ : f.deckSubgroup →* Kˣ, (((hf.artinIharaLSeries ψ)⁻¹ :
        (PowerSeries K)ˣ) : PowerSeries K) :=
    map_prod (Units.coeHom (PowerSeries K)) _ _
  have hcp : ((∏ ψ : f.deckSubgroup →* Kˣ, hf.artinIharaPoly ψ : Polynomial K) :
      PowerSeries K) = ∏ ψ : f.deckSubgroup →* Kˣ, (hf.artinIharaPoly ψ : PowerSeries K) :=
    Finset.induction_on Finset.univ (by simp) fun _ _ ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
  let u : (PowerSeries K)ˣ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp :
      IsUnit (PowerSeries.constantCoeff (1 - PowerSeries.X ^ 2 : PowerSeries K)))).unit
  have hu : (u : PowerSeries K) = 1 - PowerSeries.X ^ 2 := IsUnit.unit_spec _
  rw [Y.iharaZetaSeries_inv_eq K u hu, ← Finset.prod_inv_distrib, hvp]
  simp_rw [hf.artinIharaLSeries_inv_eq _ u hu, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← hcp, ← hf.iharaPoly_eq_prod_artinIharaPoly K]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    card_monoidHom_eq_card f.deckSubgroup K, ← Nat.card_eq_fintype_card,
    hf.card_deckSubgroup_eq_degree, hf.isCover.eulerChar_eq_degree_mul hf.connected_base]
  congr 2; ring

end ArtinFormalism

/-! ### 3. Abelian-Cover Class Number Formula and Multigraph Benchmarks -/

section ClassNumberFormula
variable {Y : SerreGraph.{u, v}} {X : SerreGraph.{w, x}}

/-- Unconditional Euler-characteristic-weighted spanning-tree identity for a finite abelian Galois
cover `f : Y.Hom X`. -/
theorem Hom.IsGaloisCover.eulerChar_mul_card_deckSubgroup_mul_spanningTreeCount {f : Y.Hom X}
    (hf : f.IsGaloisCover) [IsMulCommutative f.deckSubgroup] [Finite Y.V] [Finite Y.E]
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] (K : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [DecidableEq (f.deckSubgroup →* Kˣ)] :
    (X.eulerChar : K) * ((Nat.card f.deckSubgroup : K) * (Y.spanningTreeCount : K)) =
      (X.eulerChar : K) * ((X.spanningTreeCount : K) *
        ∏ ψ ∈ Finset.univ.erase 1, (hf.artinIharaPoly ψ).eval 1) := by
  classical
  let _ : Fintype Y.V := Fintype.ofFinite Y.V
  have : Finite X.E := Finite.of_surjective f.mapE hf.isCover.mapE_surjective
  have : Nonempty X.V := (X.connected_iff.mp hf.connected_base).1
  have hderiv := congrArg (fun p : Polynomial K ↦ p.derivative.eval 1)
    (hf.iharaPoly_eq_iharaPoly_mul_prod_erase_one K)
  rw [Y.derivative_iharaPoly_eval_one K, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_mul, X.iharaPoly_eval_one_eq_zero K, zero_mul, add_zero,
    X.derivative_iharaPoly_eval_one K, Polynomial.eval_prod] at hderiv
  rw [hf.isCover.eulerChar_eq_degree_mul hf.connected_base, ← hf.card_deckSubgroup_eq_degree,
    Int.cast_mul, Int.cast_natCast] at hderiv
  have h2 : (-2 : K) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h2 ?_
  linear_combination hderiv

/-- **Abelian-cover spanning-tree class number formula**: for any finite abelian Galois cover
`f : Y.Hom X` whose base has nonzero Euler characteristic `X.eulerChar ≠ 0`,
`|Gal(Y/X)| * κ(Y) = κ(X) * ∏_{ψ ≠ 1} h_{Y/X}(1, ψ)`. -/
theorem Hom.IsGaloisCover.card_deckSubgroup_mul_spanningTreeCount {f : Y.Hom X}
    (hf : f.IsGaloisCover) [IsMulCommutative f.deckSubgroup] [Finite Y.V] [Finite Y.E]
    [Fintype X.V] [DecidableEq X.V] [Fintype f.deckSubgroup] (hχ : X.eulerChar ≠ 0) (K : Type*)
    [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq (f.deckSubgroup →* Kˣ)] :
    (Nat.card f.deckSubgroup : K) * (Y.spanningTreeCount : K) =
      (X.spanningTreeCount : K) * ∏ ψ ∈ Finset.univ.erase 1, (hf.artinIharaPoly ψ).eval 1 :=
  mul_left_cancel₀ (Int.cast_ne_zero.mpr hχ)
    (hf.eulerChar_mul_card_deckSubgroup_mul_spanningTreeCount K)

/-- Euler characteristic of the Serre bouquet `rose α`: `1 - Nat.card α`. -/
theorem eulerChar_rose (α : Type w) :
    (rose α).eulerChar = 1 - (Nat.card α : ℤ) := by
  have hE : 2 * Nat.card (rose α).Edge = 2 * Nat.card α := (rose α).two_mul_card_edge.trans (by
    change Nat.card (α × Bool) = 2 * Nat.card α
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm])
  rw [eulerChar_def, show Nat.card (rose α).V = 1 from Nat.card_unique,
    Nat.eq_of_mul_eq_mul_left (by decide) hE]; norm_cast

@[simp, grind =] theorem eulerChar_rose_bool : (rose Bool).eulerChar = -1 := by
  rw [eulerChar_rose Bool, Nat.card_eq_fintype_card, Fintype.card_bool]; rfl

theorem eulerChar_rose_bool_ne_zero : (rose Bool).eulerChar ≠ 0 := by
  rw [eulerChar_rose_bool]; decide

/-- Gain-weighted Ihara polynomial of `rose α` over any commutative ring `R`. -/
theorem gainIharaPoly_rose (α : Type w) [Finite α] {R : Type*} [CommRing R]
    (ω : (rose α).E → R) : (rose α).gainIharaPoly ω =
      1 - Polynomial.C (∑ᶠ e : (rose α).E, ω e) * Polynomial.X +
        Polynomial.C (2 * (Nat.card α : R) - 1) * Polynomial.X ^ 2 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype (rose α).E := inferInstanceAs (Fintype (α × Bool))
  rw [gainIharaPoly_eq_det_gainIharaMatrix, Matrix.det_unique, gainIharaMatrix_apply,
    Matrix.one_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq, (rose α).degreeMatrix_apply_same,
    (rose α).gainTwistedAdjMatrix_apply_sum, finsum_eq_sum_of_fintype]
  have hdeg : Nat.card {e : (rose α).E // (rose α).src e = default} = 2 * Nat.card α := by
    let eqv : {e : (rose α).E // (rose α).src e = default} ≃ α × Bool :=
      ⟨fun e ↦ e.1, fun e ↦ ⟨e, rfl⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm]
  have hsum : (∑ e : {e : (rose α).E // (rose α).src e = default ∧ (rose α).tgt e = default},
      ω e.1) = ∑ e : (rose α).E, ω e :=
    Fintype.sum_equiv ⟨fun e ↦ e.1, fun e ↦ ⟨e, rfl, rfl⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ _ _
      fun _ ↦ rfl
  rw [hdeg, hsum, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Untwisted Ihara polynomial of `rose α` over any commutative ring `R`. -/
theorem iharaPoly_rose (α : Type w) [Finite α] (R : Type*) [CommRing R] : (rose α).iharaPoly R =
    (1 - Polynomial.X) * (1 - Polynomial.C (2 * (Nat.card α : R) - 1) * Polynomial.X) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype (rose α).E := inferInstanceAs (Fintype (α × Bool))
  have hcard : Fintype.card (rose α).E = 2 * Nat.card α := by
    change Fintype.card (α × Bool) = 2 * Nat.card α
    rw [Fintype.card_prod, Fintype.card_bool, Nat.card_eq_fintype_card, mul_comm]
  rw [← (rose α).gainIharaPoly_one R, gainIharaPoly_rose, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_one, Nat.cast_mul, Nat.cast_ofNat]
  simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1, Polynomial.C_ofNat]; ring

@[simp, grind =] theorem iharaPoly_rose_unit (R : Type*) [CommRing R] :
    (rose Unit).iharaPoly R = (1 - Polynomial.X) ^ 2 := by
  rw [iharaPoly_rose Unit R, Nat.card_unique, Nat.cast_one, mul_one,
    show (2 : R) - 1 = 1 by ring, Polynomial.C_1, one_mul, sq]

theorem iharaPoly_rose_bool (R : Type*) [CommRing R] :
    (rose Bool).iharaPoly R = (1 - Polynomial.X) * (1 - 3 * Polynomial.X) := by
  rw [iharaPoly_rose Bool R, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    show 2 * (2 : R) - 1 = 3 by ring, Polynomial.C_ofNat]

private def intUnitsSignHom (K : Type*) [Field K] : ℤˣ →* Kˣ :=
  Units.map (Int.castRingHom K).toMonoidHom

private theorem one_ne_intUnitsSignHom (K : Type*) [Field K] [CharZero K] :
    (1 : ℤˣ →* Kˣ) ≠ intUnitsSignHom K := fun h ↦ by
  have hval : (1 : K) = -1 := by
    simpa [intUnitsSignHom] using congrArg Units.val (DFunLike.congr_fun h (-1))
  exact two_ne_zero (by linear_combination hval : (2 : K) = 0)

private theorem univ_monoidHom_intUnits (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [DecidableEq (ℤˣ →* Kˣ)] : (Finset.univ : Finset (ℤˣ →* Kˣ)) = {1, intUnitsSignHom K} := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [Finset.card_pair (one_ne_intUnitsSignHom K), Finset.card_univ,
    card_monoidHom_eq_card ℤˣ K, Fintype.card_units_int]

/-- Concrete Artin factorization for the signed double cover of `rose Unit`: its Ihara polynomial is
`(1 - X^2)^2`. -/
theorem iharaPoly_derivedGraph_roseSignGain (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    ((rose Unit).derivedGraph roseSignGain isGainAssignment_roseSignGain).iharaPoly K =
      (1 - Polynomial.X ^ 2 : Polynomial K) ^ 2 := by
  classical
  let _ : Fintype (rose Unit).E := inferInstanceAs (Fintype (Unit × Bool))
  rw [(rose Unit).iharaPoly_derivedGraph isGainAssignment_roseSignGain K,
    univ_monoidHom_intUnits K, Finset.prod_pair (one_ne_intUnitsSignHom K)]
  have h1 : (rose Unit).gainIharaPoly (fun e ↦ (((1 : ℤˣ →* Kˣ) (roseSignGain e) : Kˣ) : K)) =
      (1 - Polynomial.X) ^ 2 := by simp
  have h2 : (rose Unit).gainIharaPoly
        (fun e ↦ ((intUnitsSignHom K (roseSignGain e) : Kˣ) : K)) = (1 + Polynomial.X) ^ 2 := by
    rw [gainIharaPoly_rose, finsum_eq_sum_of_fintype, Nat.card_unique]
    have hsum : (∑ e : (rose Unit).E, ((intUnitsSignHom K (roseSignGain e) : Kˣ) : K)) = -2 := by
      have hcard : Fintype.card (rose Unit).E = 2 := by change Fintype.card (Unit × Bool) = 2; simp
      simp [intUnitsSignHom, roseSignGain_apply, hcard]
    rw [hsum, Nat.cast_one, mul_one, show (2 : K) - 1 = 1 by ring]
    simp only [Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_1]; ring
  rw [h1, h2]; ring

/-- Two-petal `ℤˣ`-gain assignment on `rose Bool` fixing petal `true` and negating petal `false`. -/
def roseTwoPetalGain : (rose Bool).E → ℤˣ := fun e ↦ if e.1 then 1 else -1

@[simp, grind =] theorem roseTwoPetalGain_apply (e : (rose Bool).E) :
    roseTwoPetalGain e = if e.1 then 1 else -1 := by rfl

theorem isGainAssignment_roseTwoPetalGain : (rose Bool).IsGainAssignment roseTwoPetalGain := by
  intro ⟨b, d⟩; cases b <;> cases d <;> decide

theorem connected_derivedGraph_roseTwoPetalGain :
    ((rose Bool).derivedGraph roseTwoPetalGain isGainAssignment_roseTwoPetalGain).Connected := by
  let Y := (rose Bool).derivedGraph roseTwoPetalGain isGainAssignment_roseTwoPetalGain
  rw [Y.connected_iff, Y.preconnected_iff]
  refine ⟨⟨((1 : ℤˣ), PUnit.unit)⟩, fun ⟨u, ⟨⟩⟩ ⟨v, ⟨⟩⟩ ↦ ?_⟩
  have hstep (g : ℤˣ) : Nonempty (Y.Path (g, PUnit.unit) (-g, PUnit.unit)) := by
    let d₀ : (rose Bool).E := (false, false); let e : Y.E := (g, d₀)
    have ht : Y.tgt e = (-g, PUnit.unit) := Prod.ext
      (by change g * roseTwoPetalGain d₀ = -g; rw [roseTwoPetalGain_apply]; simp [d₀]) rfl
    exact ⟨(Y.dart e).toPath.cast rfl ht⟩
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · exact ⟨Quiver.Path.nil⟩
  · exact hstep 1
  · simpa using hstep (-1)
  · exact ⟨Quiver.Path.nil⟩

theorem isGaloisCover_derivedProj_roseTwoPetalGain :
    ((rose Bool).derivedProj isGainAssignment_roseTwoPetalGain).IsGaloisCover :=
  (rose Bool).isGaloisCover_derivedProj isGainAssignment_roseTwoPetalGain
    connected_derivedGraph_roseTwoPetalGain

/-- Concrete class-number benchmark: the connected `ℤˣ`-cover of `rose Bool` induced by
`roseTwoPetalGain` has Euler characteristic `-2` and `2` spanning trees (`2 * 2 = 1 * 4`). -/
theorem spanningTreeCount_derivedGraph_roseTwoPetalGain :
    ((rose Bool).derivedGraph roseTwoPetalGain
      isGainAssignment_roseTwoPetalGain).spanningTreeCount = 2 := by
  classical
  let K := AlgebraicClosure ℚ
  let _ : Fintype (rose Bool).E := inferInstanceAs (Fintype (Bool × Bool))
  let f := (rose Bool).derivedProj isGainAssignment_roseTwoPetalGain
  have hf : f.IsGaloisCover := isGaloisCover_derivedProj_roseTwoPetalGain
  let eqvG : ℤˣ ≃* f.deckSubgroup :=
    (rose Bool).derivedDeckMulEquiv isGainAssignment_roseTwoPetalGain
      connected_derivedGraph_roseTwoPetalGain
  let _ : Fintype f.deckSubgroup := Fintype.ofEquiv ℤˣ eqvG.toEquiv
  have : IsMulCommutative f.deckSubgroup :=
    ⟨⟨fun a b ↦ eqvG.symm.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hcls := hf.card_deckSubgroup_mul_spanningTreeCount eulerChar_rose_bool_ne_zero K
  have hcard : Nat.card f.deckSubgroup = 2 :=
    (Nat.card_congr eqvG.toEquiv.symm).trans
      (Nat.card_eq_fintype_card.trans Fintype.card_units_int)
  let ψ₀ : f.deckSubgroup →* Kˣ := (intUnitsSignHom K).comp eqvG.symm.toMonoidHom
  have hψ₀_ne : ψ₀ ≠ 1 := fun h ↦ by
    have hval : (1 : K) = -1 := by
      simpa [ψ₀, intUnitsSignHom] using congrArg Units.val (DFunLike.congr_fun h.symm (eqvG (-1)))
    exact two_ne_zero (by linear_combination hval : (2 : K) = 0)
  have herase : (Finset.univ : Finset (f.deckSubgroup →* Kˣ)).erase 1 = {ψ₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_erase.mpr ⟨hψ₀_ne, Finset.mem_univ _⟩,
      fun ψ hψ ↦ ?_⟩
    have hmem : ψ.comp eqvG.toMonoidHom ∈ (Finset.univ : Finset (ℤˣ →* Kˣ)) := Finset.mem_univ _
    rw [univ_monoidHom_intUnits K, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | hsign
    · exfalso; refine (Finset.mem_erase.mp hψ).1 (DFunLike.ext _ _ fun σ ↦ ?_)
      simpa using DFunLike.congr_fun h1 (eqvG.symm σ)
    · refine DFunLike.ext _ _ fun σ ↦ ?_
      simpa [ψ₀] using DFunLike.congr_fun hsign (eqvG.symm σ)
  have heval : (hf.artinIharaPoly ψ₀).eval 1 = 4 := by
    have hpoly : hf.artinIharaPoly ψ₀ =
        (rose Bool).gainIharaPoly (fun e ↦ (intUnitsSignHom K (roseTwoPetalGain e) : K)) := by
      have hsec : ∀ v, f.mapV (((1 : ℤˣ), v)) = v := fun _ ↦ rfl
      rw [hf.artinIharaPoly_eq_of_section hsec ψ₀, Hom.artinIharaPoly_def, gainIharaPoly_def]
      have htw := (rose Bool).twistedAdjMatrix_derivedProj_eq_gainTwistedAdjMatrix
        isGainAssignment_roseTwoPetalGain connected_derivedGraph_roseTwoPetalGain
        ((Units.coeHom K).comp (intUnitsSignHom K))
      have hhom : (Units.coeHom K).comp ψ₀ =
          ((Units.coeHom K).comp (intUnitsSignHom K)).comp eqvG.symm.toMonoidHom := by ext; rfl
      rw [hhom, htw]; rfl
    rw [hpoly, gainIharaPoly_rose, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    have hsum : (∑ e : (rose Bool).E, (intUnitsSignHom K (roseTwoPetalGain e) : K)) = 0 := by
      change ∑ e : Bool × Bool, (intUnitsSignHom K (if e.1 then 1 else -1) : K) = 0
      simp [Fintype.sum_prod_type, intUnitsSignHom]
    rw [hsum]; simp; norm_num
  rw [hcard, spanningTreeCount_rose Bool, herase, Finset.prod_singleton, heval] at hcls
  have hnat : ((2 * ((rose Bool).derivedGraph roseTwoPetalGain
      isGainAssignment_roseTwoPetalGain).spanningTreeCount : ℕ) : K) = ((4 : ℕ) : K) := by
    push_cast; linear_combination hcls
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.cast_injective hnat)

end ClassNumberFormula

end TauCeti.SerreGraph
