module

public import PaperLib.Combinatorics.Digraph.PathComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Allowed Chains, $\partial$-Invariant Chains, and GLMY Path Homology

This module develops the chain-level and homological theory of Grigor'yan–Lin–Muranov–Yau (GLMY)
path complexes and loopless digraphs under standard Lean axioms:

1. **Allowed submodules $\mathcal{A}_p(P; R)$**: `PathComplex.allowedSubmodule`, span identity
   `allowedSubmodule_eq_span`, coordinate equivalence `allowedSubmoduleEquivFinsupp`, canonical
   free basis `allowedBasis`, and finite-vertex rank formula `finrank_allowedSubmodule`.
2. **$\partial$-invariant chains $\Omega_p(P; R)$ and restricted differential**:
   `invariantSubmodule` ($\Omega_0 = \mathcal{A}_0$, $\Omega_1 = \mathcal{A}_1$,
   $\partial\Omega_{p+1} \subseteq \Omega_p$), `invariantBoundary`, and $\partial^2 = 0$.
3. **GLMY chain complex and path homology**: `ℤ`-graded `chainComplex` in
   `ModuleCat.{max u v} R`, `pathHomology`, cycle-modulo-boundary linear isomorphisms
   `pathHomologyEquiv`, `pathHomologyZeroEquiv`, and `pathHomologySuccEquiv`, bijection and
   `Digraph.Iso` invariance, Noetherian finite generation, and `HasBoundedInvariant`.
4. **Three-vertex witnesses (`Fin 3`)**: `directedTwoPathFin3` ($\Omega_2 = 0 \subsetneq
   \mathcal{A}_2$) and `transitiveTriangleFin3` ($\dim_{\mathbb{R}} \Omega_2 = 1$).

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl. Math.
  Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.PathComplex.allowedSubmodule`, `PathHomology.PathComplex.allowedBasis`,
  `PathHomology.PathComplex.finrank_allowedSubmodule`
- `PathHomology.PathComplex.invariantSubmodule`,
  `PathHomology.PathComplex.invariantBoundary`,
  `PathHomology.PathComplex.invariantBoundary_comp_invariantBoundary`
- `PathHomology.PathComplex.chainComplex`, `PathHomology.PathComplex.pathHomology`,
  `PathHomology.PathComplex.pathHomologyEquiv`, `PathHomology.PathComplex.HasBoundedInvariant`
- `Digraph.Iso.invariantSubmoduleEquiv`, `Digraph.Iso.chainComplexIso`,
  `Digraph.Iso.pathHomologyEquiv`
- `PathHomology.directedTwoPathFin3`, `PathHomology.transitiveTriangleFin3`,
  `PathHomology.invariantSubmodule_two_directedTwoPathFin3_lt`,
  `PathHomology.finrank_invariantSubmodule_two_transitiveTriangleFin3`
-/

public section

open CategoryTheory

universe u v w

namespace PathHomology
namespace PathComplex
section Homology
variable {V : Type v} {W : Type w}

/-- Submodule $\mathcal{A}_p(P; R) \subseteq \mathcal{R}_p(V; R)$ supported on `P.allowed p`. -/
def allowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    Submodule R (RegularPathSpace R V p) where
  carrier := {v | ∀ γ ∉ P.allowed p, v γ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb γ hγ := by simp [ha γ hγ, hb γ hγ]
  smul_mem' c _ ha γ hγ := by simp [ha γ hγ]

@[simp, grind =] theorem mem_allowedSubmodule_iff (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V p} :
    v ∈ P.allowedSubmodule R p ↔ ∀ γ ∉ P.allowed p, v γ = 0 := by rfl

/-- The basis element of an allowed regular `p`-path lies in `P.allowedSubmodule R p`. -/
theorem regBasisElem_mem_allowedSubmodule (P : PathComplex V) {R : Type*} [CommRing R] {p : ℕ}
    {γ : RegularPath V p} (hγ : γ ∈ P.allowed p) :
    regBasisElem R γ ∈ P.allowedSubmodule R p :=
  fun _ hδ ↦ regBasisElem_of_ne fun heq ↦ hδ (heq ▸ hγ)

/-- `P.allowedSubmodule R p` equals the `R`-span of `{regBasisElem R γ | γ ∈ P.allowed p}`. -/
theorem allowedSubmodule_eq_span (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.allowedSubmodule R p = Submodule.span R (regBasisElem R '' P.allowed p) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← Finsupp.sum_single v]
    refine Submodule.sum_mem _ fun γ hγ ↦ ?_
    have hall : γ ∈ P.allowed p := by
      by_contra hnot; exact (Finsupp.mem_support_iff.mp hγ) (hv γ hnot)
    have hsingle : Finsupp.single γ (v γ) = v γ • regBasisElem R γ := by
      ext δ; simp [regBasisElem_def]
    rw [hsingle]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hall, rfl⟩)
  · rintro _ ⟨γ, hγ, rfl⟩; exact P.regBasisElem_mem_allowedSubmodule hγ

/-- Coordinate linear isomorphism `P.allowedSubmodule R p ≃ₗ[R] (P.allowed p →₀ R)`. -/
noncomputable def allowedSubmoduleEquivFinsupp (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : P.allowedSubmodule R p ≃ₗ[R] (P.allowed p →₀ R) :=
  let toL : P.allowedSubmodule R p →ₗ[R] (P.allowed p →₀ R) :=
    (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp (P.allowedSubmodule R p).subtype
  let invL : (P.allowed p →₀ R) →ₗ[R] P.allowedSubmodule R p :=
    Finsupp.linearCombination R fun γ : P.allowed p ↦
      ⟨regBasisElem R γ.1, P.regBasisElem_mem_allowedSubmodule γ.2⟩
  have hsingle : ∀ γ : P.allowed p,
      toL ⟨regBasisElem R γ.1, P.regBasisElem_mem_allowedSubmodule γ.2⟩ =
        Finsupp.single γ 1 := fun γ ↦ by
    ext b; change regBasisElem R γ.1 b.1 = Finsupp.single γ 1 b
    by_cases h : γ = b
    · subst h; simp
    · have hne : γ.1 ≠ b.1 := fun heq ↦ h (Subtype.ext heq)
      simp [regBasisElem_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm h)]
  have hright : ∀ f : P.allowed p →₀ R, toL (invL f) = f := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single γ c =>
      have hs : Finsupp.single γ c = c • Finsupp.single γ (1 : R) := by ext; simp
      rw [hs, map_smul, map_smul]; dsimp only [invL]
      rw [Finsupp.linearCombination_single, one_smul, hsingle]
  have hleft : ∀ v : P.allowedSubmodule R p, invL (toL v) = v := by
    have hspan : ∀ x ∈ P.allowedSubmodule R p,
        ∀ hx : x ∈ P.allowedSubmodule R p, invL (toL ⟨x, hx⟩) = ⟨x, hx⟩ := by
      intro x hx_mem; rw [P.allowedSubmodule_eq_span R p] at hx_mem
      refine Submodule.span_induction (p := fun x _ ↦
        ∀ hx : x ∈ P.allowedSubmodule R p, invL (toL ⟨x, hx⟩) = ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx_mem
      · rintro _ ⟨γ, hγ, rfl⟩ hx
        have hsub : (⟨regBasisElem R γ, hx⟩ : P.allowedSubmodule R p) =
            ⟨regBasisElem R (⟨γ, hγ⟩ : P.allowed p).1,
              P.regBasisElem_mem_allowedSubmodule hγ⟩ := rfl
        rw [hsub, hsingle ⟨γ, hγ⟩]; dsimp only [invL]
        rw [Finsupp.linearCombination_single, one_smul]
      · intro hx; have h0 : (⟨0, hx⟩ : P.allowedSubmodule R p) = 0 := rfl
        rw [h0, map_zero, map_zero]
      · intro x y _ _ ihx ihy hxy
        have hadd : (⟨x + y, hxy⟩ : P.allowedSubmodule R p) =
            ⟨x, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ +
              ⟨y, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ := rfl
        rw [hadd, map_add, map_add, ihx, ihy]
      · intro c x _ ih hcx
        have hsmul : (⟨c • x, hcx⟩ : P.allowedSubmodule R p) =
            c • ⟨x, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ := rfl
        rw [hsmul, map_smul, map_smul, ih]
    exact fun v ↦ hspan v.1 v.2 v.2
  { toL with invFun := invL, left_inv := hleft, right_inv := hright }

@[simp, grind =] theorem allowedSubmoduleEquivFinsupp_apply (P : PathComplex V) (R : Type u)
    [CommRing R] {p : ℕ} (v : P.allowedSubmodule R p) (γ : P.allowed p) :
    P.allowedSubmoduleEquivFinsupp R p v γ = v.1 γ.1 := by rfl

/-- Canonical `R`-basis of `P.allowedSubmodule R p` indexed by `P.allowed p`. -/
noncomputable def allowedBasis (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    Module.Basis (P.allowed p) R (P.allowedSubmodule R p) :=
  Module.Basis.ofRepr (P.allowedSubmoduleEquivFinsupp R p)

@[simp] theorem allowedBasis_coe_apply (P : PathComplex V) (R : Type u) [CommRing R] {p : ℕ}
    (γ : P.allowed p) :
    (P.allowedBasis R p γ : RegularPathSpace R V p) = regBasisElem R γ.1 := by
  change ((Finsupp.linearCombination R fun α : P.allowed p ↦
    (⟨regBasisElem R α.1, P.regBasisElem_mem_allowedSubmodule α.2⟩ : P.allowedSubmodule R p))
      (Finsupp.single γ 1)).1 = regBasisElem R γ.1; simp

/-- Over a ring satisfying `StrongRankCondition` and finite `V`, the `finrank` of
`P.allowedSubmodule R p` equals `Nat.card (P.allowed p)`. -/
@[simp] theorem finrank_allowedSubmodule {R : Type u} [CommRing R] [StrongRankCondition R]
    [Finite V] (P : PathComplex V) (p : ℕ) :
    Module.finrank R (P.allowedSubmodule R p) = Nat.card (P.allowed p) := by
  have : Finite (RegularPath V p) := Subtype.finite
  have : Fintype (P.allowed p) := Fintype.ofFinite (P.allowed p)
  rw [Module.finrank_eq_card_basis (P.allowedBasis R p), Nat.card_eq_fintype_card]

/-- $\partial$-invariant submodule $\Omega_p(P; R) \subseteq \mathcal{R}_p(V; R)$. -/
noncomputable def invariantSubmodule (P : PathComplex V) (R : Type*) [CommRing R] :
    (p : ℕ) → Submodule R (RegularPathSpace R V p)
  | 0 => P.allowedSubmodule R 0
  | p + 1 =>
    P.allowedSubmodule R (p + 1) ⊓ (P.allowedSubmodule R p).comap (regularBoundary R V p)

@[simp, grind =] theorem invariantSubmodule_zero (P : PathComplex V) (R : Type*) [CommRing R] :
    P.invariantSubmodule R 0 = P.allowedSubmodule R 0 := by rfl

theorem invariantSubmodule_succ (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) = P.allowedSubmodule R (p + 1) ⊓
      (P.allowedSubmodule R p).comap (regularBoundary R V p) := by rfl

@[grind =] theorem mem_invariantSubmodule_succ (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V (p + 1)} :
    v ∈ P.invariantSubmodule R (p + 1) ↔
      v ∈ P.allowedSubmodule R (p + 1) ∧
        regularBoundary R V p v ∈ P.allowedSubmodule R p := by rfl

/-- Every $\partial$-invariant `p`-chain is an allowed `p`-chain. -/
theorem invariantSubmodule_le_allowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R]
    (p : ℕ) : P.invariantSubmodule R p ≤ P.allowedSubmodule R p := by
  cases p with | zero => exact le_rfl | succ _ => exact inf_le_left

/-- In degree `1`, truncation closure yields $\Omega_1(P; R) = \mathcal{A}_1(P; R)$. -/
@[simp, grind =] theorem invariantSubmodule_one (P : PathComplex V) (R : Type*) [CommRing R] :
    P.invariantSubmodule R 1 = P.allowedSubmodule R 1 := by
  rw [invariantSubmodule_succ, inf_eq_left, allowedSubmodule_eq_span P R 1, Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  change regularBoundary R V 0 (regBasisElem R γ) ∈ P.allowedSubmodule R 0
  rw [regularBoundary_regBasisElem_zero]
  exact Submodule.sub_mem _
    (P.regBasisElem_mem_allowedSubmodule (P.dropFirst_mem hγ))
    (P.regBasisElem_mem_allowedSubmodule (P.dropLast_mem hγ))

/-- `regularBoundary` maps $\Omega_{p+1}(P; R)$ into $\Omega_p(P; R)$. -/
theorem regularBoundary_mem_invariantSubmodule (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V (p + 1)} (hv : v ∈ P.invariantSubmodule R (p + 1)) :
    regularBoundary R V p v ∈ P.invariantSubmodule R p := by
  cases p with
  | zero => exact (P.mem_invariantSubmodule_succ.mp hv).2
  | succ _ =>
    rw [mem_invariantSubmodule_succ]
    exact ⟨(P.mem_invariantSubmodule_succ.mp hv).2,
      by rw [regularBoundary_regularBoundary]; exact Submodule.zero_mem _⟩

/-- Restricted GLMY differential $\partial : \Omega_{p+1}(P; R) \to \Omega_p(P; R)$. -/
noncomputable def invariantBoundary (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) →ₗ[R] P.invariantSubmodule R p :=
  ((regularBoundary R V p).domRestrict (P.invariantSubmodule R (p + 1))).codRestrict
    (P.invariantSubmodule R p) fun v ↦ P.regularBoundary_mem_invariantSubmodule v.2

@[simp, grind =] theorem invariantBoundary_coe (P : PathComplex V) (R : Type*) [CommRing R]
    {p : ℕ} (v : P.invariantSubmodule R (p + 1)) :
    (P.invariantBoundary R p v : RegularPathSpace R V p) = regularBoundary R V p v.1 := by rfl

/-- The restricted differential on $\Omega_*(P; R)$ satisfies $\partial^2 = 0$. -/
@[simp] theorem invariantBoundary_comp_invariantBoundary (P : PathComplex V) (R : Type*)
    [CommRing R] (p : ℕ) :
    (P.invariantBoundary R p).comp (P.invariantBoundary R (p + 1)) = 0 := by
  ext v : 1; apply Subtype.ext; simp

@[simp] theorem invariantBoundary_invariantBoundary (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} (v : P.invariantSubmodule R (p + 2)) :
    P.invariantBoundary R p (P.invariantBoundary R (p + 1) v) = 0 :=
  LinearMap.congr_fun (P.invariantBoundary_comp_invariantBoundary R p) v

/-- Graded objects of `P.chainComplex R`, concentrated in nonnegative degrees. -/
@[expose] noncomputable def chainComplexX (P : PathComplex V) (R : Type u) [CommRing R] :
    ℤ → ModuleCat.{max u v} R
  | Int.ofNat p => ModuleCat.of R (P.invariantSubmodule R p)
  | Int.negSucc _ => ModuleCat.of R (⊥ : Submodule R (RegularPathSpace R V 0))

/-- Differentials of `P.chainComplex R`. -/
noncomputable def chainComplexD (P : PathComplex V) (R : Type u) [CommRing R] :
    ∀ i j : ℤ, P.chainComplexX R i ⟶ P.chainComplexX R j
  | Int.ofNat (p + 1), Int.ofNat q =>
    if h : q = p then ModuleCat.ofHom (P.invariantBoundary R p) ≫ eqToHom (by subst h; rfl) else 0
  | _, _ => 0

/-- `ℤ`-graded GLMY chain complex $\Omega_\bullet(P; R)$ in `ModuleCat.{max u v} R`. -/
@[expose] noncomputable def chainComplex (P : PathComplex V) (R : Type u) [CommRing R] :
    ChainComplex (ModuleCat.{max u v} R) ℤ where
  X := P.chainComplexX R
  d := P.chainComplexD R
  shape i j hij := by
    cases i with
    | negSucc _ => rfl
    | ofNat p =>
      cases p with
      | zero => rfl
      | succ p =>
        cases j with
        | negSucc _ => rfl
        | ofNat q =>
          change (if h : q = p then _ else 0) = 0
          split_ifs with h
          · exact absurd (by subst h; rfl) hij
          · rfl
  d_comp_d' i j k _ _ := by
    cases i with
    | negSucc _ => exact Limits.zero_comp
    | ofNat p =>
      cases p with
      | zero => exact Limits.zero_comp
      | succ p =>
        cases j with
        | negSucc _ => exact Limits.comp_zero
        | ofNat q =>
          cases q with
          | zero => exact Limits.comp_zero
          | succ q =>
            cases k with
            | negSucc _ => exact Limits.comp_zero
            | ofNat r =>
              change (if h₁ : q + 1 = p then _ else 0) ≫ (if h₂ : r = q then _ else 0) = 0
              split_ifs with h₁ h₂ h₂
              · subst h₁ h₂
                change (ModuleCat.ofHom (P.invariantBoundary R (r + 1)) ≫ 𝟙 _) ≫
                  (ModuleCat.ofHom (P.invariantBoundary R r) ≫ 𝟙 _) = 0
                rw [Category.comp_id, Category.comp_id, ← ModuleCat.ofHom_comp,
                  P.invariantBoundary_comp_invariantBoundary R r, ModuleCat.ofHom_zero]
              · exact Limits.comp_zero
              · exact Limits.zero_comp
              · exact Limits.zero_comp

/-- In nonnegative degree `p : ℕ`, `(P.chainComplex R).X p` is `P.invariantSubmodule R p`. -/
@[simp] theorem chainComplex_X_ofNat (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.chainComplex R).X (p : ℤ) = ModuleCat.of R (P.invariantSubmodule R p) := by rfl

/-- In strictly negative degrees `i < 0`, `(P.chainComplex R).X i` is a subsingleton. -/
theorem subsingleton_chainComplex_X_of_lt_zero (P : PathComplex V) (R : Type u) [CommRing R]
    {i : ℤ} (hi : i < 0) : Subsingleton ((P.chainComplex R).X i) := by
  cases i with
  | ofNat p => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg p))
  | negSucc _ =>
    exact inferInstanceAs (Subsingleton (⊥ : Submodule R (RegularPathSpace R V 0)))

/-- Definitional linear equivalence `(P.chainComplex R).X (p : ℤ) ≃ₗ[R] P.invariantSubmodule R p`.
-/
noncomputable def chainComplexXEquiv (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    ((P.chainComplex R).X (p : ℤ)) ≃ₗ[R] P.invariantSubmodule R p :=
  LinearEquiv.refl R (P.invariantSubmodule R p)

/-- Differential of `P.chainComplex R` from degree `p + 1` to degree `p`. -/
@[simp] theorem chainComplex_d_succ (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.chainComplex R).d ((p : ℤ) + 1) (p : ℤ) =
      ModuleCat.ofHom (P.invariantBoundary R p) := by
  ext v
  change (P.chainComplexD R (Int.ofNat (p + 1)) (Int.ofNat p)) v = P.invariantBoundary R p v
  simp only [chainComplexD, ↓reduceDIte]
  rfl

/-- Differential of `P.chainComplex R` from degree `0` to degree `-1` is zero. -/
@[simp] theorem chainComplex_d_zero_negOne (P : PathComplex V) (R : Type u) [CommRing R] :
    (P.chainComplex R).d (0 : ℤ) (-1 : ℤ) = 0 := by rfl

/-- Outgoing differential from $\Omega_p(P; R)$ into $\mathcal{R}_{p-1}(V; R)$. -/
noncomputable def invariantBoundaryPrev (P : PathComplex V) (R : Type u) [CommRing R] :
    (p : ℕ) → P.invariantSubmodule R p →ₗ[R] RegularPathSpace R V (p - 1)
  | 0 => 0
  | p + 1 => (P.invariantSubmodule R p).subtype.comp (P.invariantBoundary R p)

@[simp] theorem ker_invariantBoundaryPrev_zero (P : PathComplex V) (R : Type u) [CommRing R] :
    LinearMap.ker (P.invariantBoundaryPrev R 0) = ⊤ := LinearMap.ker_zero

@[simp] theorem ker_invariantBoundaryPrev_succ (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : LinearMap.ker (P.invariantBoundaryPrev R (p + 1)) =
      LinearMap.ker (P.invariantBoundary R p) := by
  ext v; simp [invariantBoundaryPrev, Subtype.ext_iff]

/-- Map from $\Omega_{p+1}(P; R)$ into `p`-cycles of `P.invariantBoundaryPrev R p`. -/
noncomputable def invariantToCycles (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) →ₗ[R] LinearMap.ker (P.invariantBoundaryPrev R p) :=
  (P.invariantBoundary R p).codRestrict (LinearMap.ker (P.invariantBoundaryPrev R p)) fun v ↦ by
    cases p with
    | zero => simp
    | succ m =>
      rw [ker_invariantBoundaryPrev_succ, LinearMap.mem_ker]
      exact P.invariantBoundary_invariantBoundary v

@[simp] theorem invariantToCycles_coe (P : PathComplex V) (R : Type u) [CommRing R] {p : ℕ}
    (v : P.invariantSubmodule R (p + 1)) :
    (P.invariantToCycles R p v : P.invariantSubmodule R p) = P.invariantBoundary R p v := by rfl

/-- The `p`-th GLMY path homology `R`-module $H_p(P; R) := H_p(\Omega_\bullet(P; R))$. -/
noncomputable def pathHomology (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    ModuleCat.{max u v} R := (P.chainComplex R).homology (p : ℤ)

theorem pathHomology_def (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    P.pathHomology R p = (P.chainComplex R).homology (p : ℤ) := by rfl

private noncomputable def scQuotientEquivOfEq {R : Type u} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {K₁ K₂ : Submodule R M} (hK : K₁ = K₂)
    {N : Type*} [AddCommGroup N] [Module R N] (f : N →ₗ[R] M)
    (hf₁ : ∀ x, f x ∈ K₁) (hf₂ : ∀ x, f x ∈ K₂) :
    (K₁ ⧸ LinearMap.range (f.codRestrict K₁ hf₁)) ≃ₗ[R]
      (K₂ ⧸ LinearMap.range (f.codRestrict K₂ hf₂)) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq K₁ K₂ hK) (by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha⟩, heq⟩
      exact ⟨a, Subtype.ext ((congrArg Subtype.val ha).trans (congrArg Subtype.val heq))⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨f a, hf₁ a⟩, ⟨a, rfl⟩, Subtype.ext (congrArg Subtype.val ha)⟩)

/-- Explicit cycle-modulo-boundary linear isomorphism
$H_p(P; R) \simeq_R \ker(\partial_p) / \mathrm{im}(\partial_{p+1})$ for all `p : ℕ`. -/
noncomputable def pathHomologyEquiv (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.pathHomology R p) ≃ₗ[R]
      (LinearMap.ker (P.invariantBoundaryPrev R p) ⧸ LinearMap.range (P.invariantToCycles R p)) :=
  let K := P.chainComplex R
  let n : ℤ := (p : ℤ); let m : ℤ := (p : ℤ) - 1; let q : ℤ := ((p + 1 : ℕ) : ℤ)
  have hm : (ComplexShape.down ℤ).next n = m := by simp [n, m]
  have hq : (ComplexShape.down ℤ).prev n = q := by simp [n, q]
  let Z := LinearMap.ker (P.invariantBoundaryPrev R p)
  let j : Z →ₗ[R] K.X n := Z.subtype
  have hd_iff : ∀ x : P.invariantSubmodule R p, K.d n m x = 0 ↔ x ∈ Z := fun x ↦ by
    cases p with
    | zero =>
      change (P.chainComplex R).d (0 : ℤ) (-1 : ℤ) x = 0 ↔
        x ∈ LinearMap.ker (P.invariantBoundaryPrev R 0)
      rw [P.chainComplex_d_zero_negOne R, P.ker_invariantBoundaryPrev_zero R]
      exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ rfl⟩
    | succ k =>
      have hm_eq : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      change (P.chainComplex R).d ((k : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - 1) x = 0 ↔
        x ∈ LinearMap.ker (P.invariantBoundaryPrev R (k + 1))
      rw [hm_eq, P.chainComplex_d_succ R k, P.ker_invariantBoundaryPrev_succ R k]; rfl
  have hj : ∀ z : Z, K.d n m (j z) = 0 := fun z ↦ (hd_iff z.1).mpr z.2
  have hsurj : Function.Surjective (K.moduleCatHomologyClass hm j hj) :=
    K.moduleCatHomologyClass_surjective hm j hj fun x hx ↦ ⟨⟨x, (hd_iff x).mp hx⟩, rfl⟩
  have hker : LinearMap.ker (K.moduleCatHomologyClass hm j hj) =
      LinearMap.range (P.invariantToCycles R p) := by
    ext z
    rw [LinearMap.mem_ker, K.moduleCatHomologyClass_eq_zero_iff hm j hj hq, LinearMap.mem_range]
    change (∃ y : P.invariantSubmodule R (p + 1),
      (P.chainComplex R).d ((p : ℤ) + 1) (p : ℤ) y = z.1) ↔
      ∃ y : P.invariantSubmodule R (p + 1), P.invariantToCycles R p y = z
    rw [P.chainComplex_d_succ R p]
    exact exists_congr fun y ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  ((K.moduleCatHomologyClass hm j hj).quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)

/-- Degree-`0` path homology linear isomorphism
$H_0(P; R) \simeq_R \Omega_0(P; R) / \mathrm{im}(\partial_1)$. -/
noncomputable def pathHomologyZeroEquiv (P : PathComplex V) (R : Type u) [CommRing R] :
    (P.pathHomology R 0) ≃ₗ[R]
      (P.invariantSubmodule R 0 ⧸ LinearMap.range (P.invariantBoundary R 0)) :=
  (P.pathHomologyEquiv R 0).trans <|
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ (P.ker_invariantBoundaryPrev_zero R)) (by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_range]
      exact ⟨by rintro ⟨_, ⟨a, rfl⟩, ha⟩; exact ⟨a, ha⟩,
        by rintro ⟨a, ha⟩; exact ⟨P.invariantToCycles R 0 a, ⟨a, rfl⟩, ha⟩⟩)

/-- Positive-degree path homology linear isomorphism
$H_{p+1}(P; R) \simeq_R \ker(\partial_{p+1}) / \mathrm{im}(\partial_{p+2})$. -/
noncomputable def pathHomologySuccEquiv (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.pathHomology R (p + 1)) ≃ₗ[R]
      (LinearMap.ker (P.invariantBoundary R p) ⧸
        LinearMap.range ((P.invariantBoundary R (p + 1)).codRestrict
          (LinearMap.ker (P.invariantBoundary R p)) fun v ↦
            P.invariantBoundary_invariantBoundary v)) :=
  (P.pathHomologyEquiv R (p + 1)).trans <|
    scQuotientEquivOfEq (P.ker_invariantBoundaryPrev_succ R p) (P.invariantBoundary R (p + 1)) _ _

/-- Linear equivalence on `invariantSubmodule` induced by `e : V ≃ W`. -/
noncomputable def invariantSubmoduleMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) :
    P.invariantSubmodule R p ≃ₗ[R] (P.mapEquiv e).invariantSubmodule R p :=
  (RegularPathSpace.mapEquiv R e p).submoduleMap (P.invariantSubmodule R p) |>.trans <|
    LinearEquiv.ofEq _ _ <| by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      refine ⟨?_, fun hw ↦ ⟨(RegularPathSpace.mapEquiv R e p).symm w, ?_,
        (RegularPathSpace.mapEquiv R e p).apply_symm_apply w⟩⟩
      · rintro ⟨v, hv, rfl⟩
        cases p with
        | zero =>
          rw [invariantSubmodule_zero, mem_allowedSubmodule_iff] at hv ⊢
          intro γ hγ; rw [RegularPathSpace.mapEquiv_apply]
          exact hv _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
        | succ m =>
          rw [mem_invariantSubmodule_succ] at hv ⊢
          refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
          · rw [RegularPathSpace.mapEquiv_apply]
            exact hv.1 _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
          · rw [regularBoundary_mapEquiv, RegularPathSpace.mapEquiv_apply]
            exact hv.2 _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
      · rw [RegularPathSpace.mapEquiv_symm]
        cases p with
        | zero =>
          rw [invariantSubmodule_zero, mem_allowedSubmodule_iff] at hw ⊢
          intro γ hγ; rw [RegularPathSpace.mapEquiv_apply]
          exact hw _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)
        | succ m =>
          rw [mem_invariantSubmodule_succ] at hw ⊢
          refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
          · rw [RegularPathSpace.mapEquiv_apply]
            exact hw.1 _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)
          · rw [regularBoundary_mapEquiv, RegularPathSpace.mapEquiv_apply]
            exact hw.2 _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)

@[simp] theorem invariantSubmoduleMapEquiv_coe (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) {p : ℕ} (v : P.invariantSubmodule R p) :
    (P.invariantSubmoduleMapEquiv R e p v : RegularPathSpace R W p) =
      RegularPathSpace.mapEquiv R e p v.1 := by rfl

/-- `invariantSubmoduleMapEquiv` commutes with `invariantBoundary`. -/
theorem invariantBoundary_invariantSubmoduleMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) (v : P.invariantSubmodule R (p + 1)) :
    (P.mapEquiv e).invariantBoundary R p (P.invariantSubmoduleMapEquiv R e (p + 1) v) =
      P.invariantSubmoduleMapEquiv R e p (P.invariantBoundary R p v) := by
  apply Subtype.ext
  rw [invariantBoundary_coe, invariantSubmoduleMapEquiv_coe, invariantSubmoduleMapEquiv_coe,
    invariantBoundary_coe, regularBoundary_mapEquiv]

/-- Isomorphism of `ℤ`-graded GLMY chain complexes induced by a vertex equivalence `e : V ≃ V'`
in the same universe. -/
noncomputable def chainComplexMapIso {V' : Type v} (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ V') : P.chainComplex R ≅ (P.mapEquiv e).chainComplex R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ match i with
      | Int.ofNat p => (P.invariantSubmoduleMapEquiv R e p).toModuleIso
      | Int.negSucc _ =>
        ((RegularPathSpace.mapEquiv R e 0).submoduleMap ⊥ |>.trans
          (LinearEquiv.ofEq _ _ (Submodule.map_bot _))).toModuleIso)
    (fun i j hij ↦ by
      cases i with
      | negSucc _ =>
        dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
      | ofNat p =>
        cases p with
        | zero =>
          dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
        | succ p =>
          cases j with
          | negSucc _ =>
            dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
          | ofNat q =>
            have hqp : q = p := by
              have hij' : (q : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := hij
              omega
            subst hqp
            change (P.invariantSubmoduleMapEquiv R e (q + 1)).toModuleIso.hom ≫
                ((P.mapEquiv e).chainComplex R).d ((q : ℤ) + 1) (q : ℤ) =
              (P.chainComplex R).d ((q : ℤ) + 1) (q : ℤ) ≫
                (P.invariantSubmoduleMapEquiv R e q).toModuleIso.hom
            rw [(P.mapEquiv e).chainComplex_d_succ R q, P.chainComplex_d_succ R q]
            ext v
            exact P.invariantBoundary_invariantSubmoduleMapEquiv R e q v)

/-- Linear equivalence on `pathHomology` induced by `e : V ≃ W`. -/
noncomputable def pathHomologyMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) :
    (P.pathHomology R p) ≃ₗ[R] ((P.mapEquiv e).pathHomology R p) := by
  have hker : ∀ v : P.invariantSubmodule R p,
      P.invariantSubmoduleMapEquiv R e p v ∈
        LinearMap.ker ((P.mapEquiv e).invariantBoundaryPrev R p) ↔
      v ∈ LinearMap.ker (P.invariantBoundaryPrev R p) := fun v ↦ by
    cases p with
    | zero => simp
    | succ m =>
      rw [ker_invariantBoundaryPrev_succ, ker_invariantBoundaryPrev_succ, LinearMap.mem_ker,
        LinearMap.mem_ker, P.invariantBoundary_invariantSubmoduleMapEquiv R e m v,
        LinearEquiv.map_eq_zero_iff]
  let eKer : LinearMap.ker (P.invariantBoundaryPrev R p) ≃ₗ[R]
      LinearMap.ker ((P.mapEquiv e).invariantBoundaryPrev R p) :=
    ((P.invariantSubmoduleMapEquiv R e p).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (by
        ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨by rintro ⟨v, hv, rfl⟩; exact (hker v).mpr hv,
          fun hw ↦ ⟨(P.invariantSubmoduleMapEquiv R e p).symm w,
            (hker _).mp (by simpa using hw), by simp⟩⟩))
  have heqRange : (LinearMap.range (P.invariantToCycles R p)).map eKer.toLinearMap =
      LinearMap.range ((P.mapEquiv e).invariantToCycles R p) := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, heq⟩
      refine ⟨P.invariantSubmoduleMapEquiv R e (p + 1) a, Subtype.ext ?_⟩
      have heq' : (eKer (P.invariantToCycles R p a)).1 = y := congrArg Subtype.val heq
      simpa [eKer, P.invariantBoundary_invariantSubmoduleMapEquiv R e p a] using heq'
    · rintro ⟨b, hb⟩
      let a := (P.invariantSubmoduleMapEquiv R e (p + 1)).symm b
      refine ⟨P.invariantToCycles R p a, ⟨a, rfl⟩, Subtype.ext ?_⟩
      have hba : P.invariantSubmoduleMapEquiv R e (p + 1) a = b :=
        (P.invariantSubmoduleMapEquiv R e (p + 1)).apply_symm_apply b
      have hb' : (P.mapEquiv e).invariantBoundary R p b = y := congrArg Subtype.val hb
      simpa [eKer, ← P.invariantBoundary_invariantSubmoduleMapEquiv R e p a, hba] using hb'
  exact (P.pathHomologyEquiv R p).trans <|
    (Submodule.Quotient.equiv _ _ eKer heqRange).trans ((P.mapEquiv e).pathHomologyEquiv R p).symm

/-- Over a Noetherian commutative ring and finite vertex type `V`, `P.invariantSubmodule R p` is
finitely generated. -/
instance instModuleFiniteInvariantSubmodule {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite V] (P : PathComplex V) (p : ℕ) : Module.Finite R (P.invariantSubmodule R p) := by
  have : Finite (RegularPath V p) := Subtype.finite
  have : IsNoetherian R (RegularPathSpace R V p) :=
    isNoetherian_of_isNoetherianRing_of_finite R (RegularPathSpace R V p)
  exact inferInstance

/-- Over a Noetherian commutative ring and finite vertex type `V`, `(P.chainComplex R).X i` is
finitely generated. -/
instance instModuleFiniteChainComplexX {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    (P : PathComplex V) (i : ℤ) : Module.Finite R ((P.chainComplex R).X i) := by
  cases i with
  | ofNat p => exact P.instModuleFiniteInvariantSubmodule p
  | negSucc _ =>
    change Module.Finite R (⊥ : Submodule R (RegularPathSpace R V 0)); infer_instance

/-- Over a Noetherian commutative ring and finite vertex type `V`, `P.pathHomology R p` is
finitely generated. -/
instance instModuleFinitePathHomology {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    (P : PathComplex V) (p : ℕ) : Module.Finite R (P.pathHomology R p) := by
  have : IsNoetherian R (P.invariantSubmodule R p) :=
    isNoetherian_of_isNoetherianRing_of_finite R (P.invariantSubmodule R p)
  exact Module.Finite.equiv (P.pathHomologyEquiv R p).symm

/-- `P` has bounded $\partial$-invariant chains over `R` if $\Omega_p(P; R)$ is trivial above some
degree `N`. -/
def HasBoundedInvariant (P : PathComplex V) (R : Type*) [CommRing R] : Prop :=
  ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p)

theorem hasBoundedInvariant_def (P : PathComplex V) (R : Type*) [CommRing R] :
    P.HasBoundedInvariant R = ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p) := by rfl

@[grind =] theorem hasBoundedInvariant_iff (P : PathComplex V) (R : Type*) [CommRing R] :
    P.HasBoundedInvariant R ↔ ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p) := by rfl

/-- If `P.allowed p` is empty above `N`, then `P` has bounded $\partial$-invariant chains. -/
theorem hasBoundedInvariant_of_allowed_empty_above {P : PathComplex V} (R : Type*) [CommRing R]
    (N : ℕ) (hN : ∀ p > N, P.allowed p = ∅) : P.HasBoundedInvariant R := by
  rw [hasBoundedInvariant_iff]
  refine ⟨N, fun p hp ↦ ?_⟩
  have hbot : P.invariantSubmodule R p = ⊥ := by
    refine le_bot_iff.mp (le_trans (P.invariantSubmodule_le_allowedSubmodule R p) ?_)
    intro v hv; rw [mem_allowedSubmodule_iff, hN p hp] at hv
    ext γ; exact hv γ (Set.notMem_empty γ)
  rw [hbot]; infer_instance

/-- Every degree-truncated path complex `P.truncate N` has bounded $\partial$-invariant chains. -/
theorem hasBoundedInvariant_truncate (P : PathComplex V) (R : Type*) [CommRing R] (N : ℕ) :
    (P.truncate N).HasBoundedInvariant R :=
  hasBoundedInvariant_of_allowed_empty_above R N fun _ hp ↦ truncate_allowed_of_gt P hp

/-- Under `P.HasBoundedInvariant R` over a nontrivial commutative ring `R`, only finitely many
degrees `i : ℤ` have nonzero `Module.finrank R ((P.chainComplex R).X i)`. -/
theorem finite_finrank_chainComplex_X_ne_zero {R : Type u} [CommRing R] [Nontrivial R]
    {P : PathComplex V} (hP : P.HasBoundedInvariant R) :
    {i : ℤ | Module.finrank R ((P.chainComplex R).X i) ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := (P.hasBoundedInvariant_iff R).mp hP
  have : StrongRankCondition R := commRing_strongRankCondition R
  refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi
  cases i with
  | negSucc k =>
    have : Subsingleton ((P.chainComplex R).X (Int.negSucc k)) :=
      P.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero k)
    exact absurd Module.finrank_zero_of_subsingleton hi
  | ofNat p =>
    change (0 : ℤ) ≤ (p : ℤ) ∧ (p : ℤ) ≤ (N : ℤ)
    refine ⟨Int.natCast_nonneg p, ?_⟩
    by_contra hgt
    have hp : p > N := by omega
    have : Subsingleton ((P.chainComplex R).X (Int.ofNat p)) := hN p hp
    exact hi Module.finrank_zero_of_subsingleton

end Homology
end PathComplex
end PathHomology

namespace Digraph
section IsoHomology
variable {R : Type u} {V : Type v} {W : Type w}

private noncomputable def invariantSubmoduleCongr {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) :
    P₁.invariantSubmodule R p ≃ₗ[R] P₂.invariantSubmodule R p := by
  cases h; exact LinearEquiv.refl R _

private noncomputable def pathHomologyCongr {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) :
    (P₁.pathHomology R p) ≃ₗ[R] (P₂.pathHomology R p) := by
  cases h; exact LinearEquiv.refl R _

/-- A digraph isomorphism `φ : G₁.Iso G₂` induces an `R`-linear isomorphism on
$\partial$-invariant chain spaces $\Omega_p$ in every degree `p : ℕ`. -/
noncomputable def Iso.invariantSubmoduleEquiv [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ) :
    (G₁.pathComplex hG₁).invariantSubmodule R p ≃ₗ[R]
      (G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).invariantSubmodule R p :=
  ((G₁.pathComplex hG₁).invariantSubmoduleMapEquiv R φ.toEquiv p).trans
    (invariantSubmoduleCongr (φ.mapEquiv_pathComplex hG₁) R p)

/-- A digraph isomorphism `φ : G₁.Iso G₂` between loopless digraphs in the same vertex universe
induces an isomorphism of GLMY chain complexes. -/
noncomputable def Iso.chainComplexIso {V' : Type v} [CommRing R] [Nonempty V] [Nonempty V']
    {G₁ : Digraph V} {G₂ : Digraph V'} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) :
    (G₁.pathComplex hG₁).chainComplex R ≅
      (G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).chainComplex R :=
  ((G₁.pathComplex hG₁).chainComplexMapIso R φ.toEquiv) ≪≫
    eqToIso (congrArg (fun P : PathHomology.PathComplex V' ↦ P.chainComplex R)
      (φ.mapEquiv_pathComplex hG₁))

/-- A digraph isomorphism `φ : G₁.Iso G₂` induces an `R`-linear isomorphism on GLMY path homology
in every degree `p : ℕ`. -/
noncomputable def Iso.pathHomologyEquiv [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ) :
    ((G₁.pathComplex hG₁).pathHomology R p) ≃ₗ[R]
      ((G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).pathHomology R p) :=
  ((G₁.pathComplex hG₁).pathHomologyMapEquiv R φ.toEquiv p).trans
    (pathHomologyCongr (φ.mapEquiv_pathComplex hG₁) R p)

end IsoHomology
end Digraph

namespace PathHomology
section FinThreeWitnesses

/-- Directed `2`-path `0 → 1 → 2` on `Fin 3` without the shortcut arc `0 → 2`. -/
def directedTwoPathFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Constructive decidability of adjacency in `directedTwoPathFin3`. -/
instance instDecidableRelDirectedTwoPathFin3Adj : DecidableRel directedTwoPathFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

/-- `directedTwoPathFin3` is loopless. -/
theorem isLoopless_directedTwoPathFin3 : directedTwoPathFin3.IsLoopless := by
  intro v hv; rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)

/-- Transitive triangle on `Fin 3` with arcs `0 → 1`, `1 → 2`, and `0 → 2`. -/
def transitiveTriangleFin3 : Digraph (Fin 3) where Adj u v := u < v

/-- Constructive decidability of adjacency in `transitiveTriangleFin3`. -/
instance instDecidableRelTransitiveTriangleFin3Adj : DecidableRel transitiveTriangleFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u < v))

/-- `transitiveTriangleFin3` is loopless. -/
theorem isLoopless_transitiveTriangleFin3 : transitiveTriangleFin3.IsLoopless :=
  fun _ hv ↦ lt_irrefl _ hv

private def path012Fin3 : RegularPath (Fin 3) 2 :=
  ⟨![0, 1, 2], ElementaryPath.isRegular_iff.mpr fun k ↦ by fin_cases k <;> decide⟩

private theorem eq_path012Fin3_of_mem_directedTwoPath {γ : RegularPath (Fin 3) 2}
    (hγ : γ ∈ (directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3).allowed 2) :
    γ = path012Fin3 := by
  have h := Digraph.mem_pathComplex_allowed_iff.mp hγ
  have h0 : (γ.1 0 = 0 ∧ γ.1 1 = 1) ∨ (γ.1 0 = 1 ∧ γ.1 1 = 2) := h 0
  have h1 : (γ.1 1 = 0 ∧ γ.1 2 = 1) ∨ (γ.1 1 = 1 ∧ γ.1 2 = 2) := h 1
  apply RegularPath.ext; intro k
  fin_cases k <;> rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    simp_all [path012Fin3]

/-- On `directedTwoPathFin3`, `allowed 2` is nonempty while $\Omega_2 = \bot$, demonstrating
$\Omega_2(P) \subsetneq \mathcal{A}_2(P)$. -/
theorem invariantSubmodule_two_directedTwoPathFin3_lt :
    let P := directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3
    (P.allowed 2).Nonempty ∧ P.invariantSubmodule ℝ 2 = ⊥ ∧
      P.invariantSubmodule ℝ 2 < P.allowedSubmodule ℝ 2 := by
  dsimp only
  let P := directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3
  have hall : path012Fin3 ∈ P.allowed 2 := by
    rw [Digraph.mem_pathComplex_allowed_iff]; intro k; fin_cases k <;> decide
  have hbot : P.invariantSubmodule ℝ 2 = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have hv' := (P.mem_invariantSubmodule_succ (p := 1)).mp hv
    have hv_eq : v = v path012Fin3 • regBasisElem ℝ path012Fin3 := by
      ext γ; by_cases hγ : γ = path012Fin3
      · subst hγ; simp
      · have hnot : γ ∉ P.allowed 2 := fun hm ↦ hγ (eq_path012Fin3_of_mem_directedTwoPath hm)
        simp [hv'.1 γ hnot, regBasisElem_of_ne (Ne.symm hγ)]
    let e02 : RegularPath (Fin 3) 1 := RegularPath.pair (by decide : (0 : Fin 3) ≠ 2)
    have he02_not : e02 ∉ P.allowed 1 := by
      rw [Digraph.mem_pathComplex_allowed_iff]; intro h; have h0 := h 0
      simp [e02, directedTwoPathFin3] at h0
    have hbd0 := hv'.2 e02 he02_not
    rw [hv_eq, map_smul, regularBoundary_regBasisElem, Fin.sum_univ_three] at hbd0
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hbd0
    have hterm0 : (if h : (path012Fin3.1.deleteAt 0).IsRegular then
        (-1 : ℝ) ^ (0 : ℕ) • regBasisElem ℝ ⟨path012Fin3.1.deleteAt 0, h⟩ else 0) e02 = 0 := by
      split_ifs with h0
      · rw [Finsupp.smul_apply, regBasisElem_of_ne]
        · simp
        · intro heq; have hval := congrArg (fun x : RegularPath (Fin 3) 1 ↦ x.1 0) heq
          simp [e02, path012Fin3] at hval
      · rfl
    have hterm1 : (if h : (path012Fin3.1.deleteAt 1).IsRegular then
        (-1 : ℝ) ^ (1 : ℕ) • regBasisElem ℝ ⟨path012Fin3.1.deleteAt 1, h⟩ else 0) e02 = -1 := by
      have hr1 : (path012Fin3.1.deleteAt 1).IsRegular := by
        rw [ElementaryPath.isRegular_iff]; intro k; fin_cases k; simp [path012Fin3]
      split_ifs
      have heq1 : (⟨path012Fin3.1.deleteAt 1, hr1⟩ : RegularPath (Fin 3) 1) = e02 := by
        apply RegularPath.ext; intro k; fin_cases k <;> simp [e02, path012Fin3]
      rw [heq1, Finsupp.smul_apply, regBasisElem_self]; norm_num
    have hterm2 : (if h : (path012Fin3.1.deleteAt 2).IsRegular then
        (-1 : ℝ) ^ (2 : ℕ) • regBasisElem ℝ ⟨path012Fin3.1.deleteAt 2, h⟩ else 0) e02 = 0 := by
      split_ifs with h2
      · rw [Finsupp.smul_apply, regBasisElem_of_ne]
        · simp
        · intro heq; have hval := congrArg (fun x : RegularPath (Fin 3) 1 ↦ x.1 1) heq
          simp only [e02, ElementaryPath.deleteAt_apply, RegularPath.pair_coe,
            ElementaryPath.pair_one, path012Fin3] at hval; revert hval; decide
      · rfl
    rw [hterm0, hterm1, hterm2] at hbd0
    have hc : v path012Fin3 = 0 := by norm_num at hbd0; exact hbd0
    rw [hv_eq, hc, zero_smul]; exact Submodule.zero_mem _
  have hne_bot : P.allowedSubmodule ℝ 2 ≠ ⊥ := by
    intro h; have hmem := P.regBasisElem_mem_allowedSubmodule (R := ℝ) hall
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg (fun f : RegularPathSpace ℝ (Fin 3) 2 ↦ f path012Fin3) hmem; simp at this
  exact ⟨⟨path012Fin3, hall⟩, hbot,
    lt_of_le_of_ne (P.invariantSubmodule_le_allowedSubmodule ℝ 2) (hbot.trans_ne hne_bot.symm)⟩

/-- Adding `0 → 2` in `transitiveTriangleFin3` makes $\Omega_2 = \mathcal{A}_2$ one-dimensional
over `ℝ`. -/
theorem finrank_invariantSubmodule_two_transitiveTriangleFin3 :
    let P := transitiveTriangleFin3.pathComplex isLoopless_transitiveTriangleFin3
    P.invariantSubmodule ℝ 2 = P.allowedSubmodule ℝ 2 ∧
      Module.finrank ℝ (P.invariantSubmodule ℝ 2) = 1 := by
  dsimp only
  let P := transitiveTriangleFin3.pathComplex isLoopless_transitiveTriangleFin3
  have hall_eq : P.allowed 2 = {path012Fin3} := by
    ext γ; rw [Digraph.mem_pathComplex_allowed_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
    · intro h
      have h0 : (γ.1 0).val < (γ.1 1).val := h 0
      have h1 : (γ.1 1).val < (γ.1 2).val := h 1
      have h2 := (γ.1 2).isLt
      apply RegularPath.ext; intro k; fin_cases k <;> ext <;> simp [path012Fin3] <;> omega
    · rintro rfl k; fin_cases k <;> decide
  have hinv : P.invariantSubmodule ℝ 2 = P.allowedSubmodule ℝ 2 := by
    refine le_antisymm (P.invariantSubmodule_le_allowedSubmodule ℝ 2) ?_
    rw [PathComplex.allowedSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩; rw [hall_eq, Set.mem_singleton_iff] at hγ; subst hγ
    change regBasisElem ℝ path012Fin3 ∈ P.invariantSubmodule ℝ (1 + 1)
    rw [PathComplex.mem_invariantSubmodule_succ]
    refine ⟨P.regBasisElem_mem_allowedSubmodule (by rw [hall_eq]; rfl), ?_⟩
    rw [regularBoundary_regBasisElem]; refine Submodule.sum_mem _ fun q _ ↦ ?_
    split_ifs with hr
    · refine Submodule.smul_mem _ _ (P.regBasisElem_mem_allowedSubmodule ?_)
      rw [Digraph.mem_pathComplex_allowed_iff]; intro k
      fin_cases q <;> fin_cases k <;>
        simp only [ElementaryPath.deleteAt_apply, transitiveTriangleFin3, path012Fin3] <;> decide
    · exact Submodule.zero_mem _
  refine ⟨hinv, ?_⟩; rw [hinv, PathComplex.finrank_allowedSubmodule, hall_eq]; simp

end FinThreeWitnesses
end PathHomology
