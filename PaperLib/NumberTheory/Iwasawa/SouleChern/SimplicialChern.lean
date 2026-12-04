module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Universal Splitting Chern Classes, Determinant First Chern Class, and Weyl Sharpness

Building on `PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl`, this module develops
inner-conjugation-invariant representation assignments and their Weyl-invariant torus restrictions,
Soulé's universal Kummer splitting Chern classes, Whitney sum and rank-one stabilization laws,
Cartan–Grothendieck–Soulé splitting uniqueness, global extension of the first Chern class via
$\det$ together with vanishing on $\mathrm{SL}_n(R)$ and the elementary subgroup $E_n(R)$, the
exact Weyl sharpness criterion for coordinate root classes, and concrete arithmetic and
cohomological sharpness witnesses on $\mathrm{GL}_2(\mathbb{Z}[1/3])$ and
$\mathrm{GL}_3(\mathbb{Q})$.

## Main declarations

- `Iwasawa.SouleChern.Simplicial.IsConjInvariantGLAssignment`, `restrictGLAssignmentToTorus`,
  `weylInvariantTorusSubalgebra`, `restrictGLAssignmentToTorus_mem_weylInvariant`: Weyl invariance
  of inner-conjugation-invariant representation invariants.
- `Iwasawa.SouleChern.Simplicial.KummerLineHom`, `torusUniversalTotalChernPoly`,
  `torusUniversalChernClass`, `torusRepChernClass`, `eq_torusUniversalChernClass_of_whitney_norm`:
  universal Kummer splitting Chern classes and uniqueness.
- `Iwasawa.SouleChern.Simplicial.globalFirstChernClass`, `stableFirstChernClass`,
  `k1FirstChernClass`, `globalFirstChernClass_specialLinearGroup`,
  `globalFirstChernClass_elementarySubgroup`: determinant first Chern class and $\mathrm{SL}_n$ /
  $E_n$ vanishing.
- `Iwasawa.SouleChern.Simplicial.exists_conjInvariant_extension_torusRepRootClass_iff`,
  `gl2_zInv3_chern_witness`, `gl2_zInv3_groupCohomology_sharpness`,
  `gl2_zInv3_singularCohomology_sharpness`, `gl3_rat_threeAdic_chern_witness`,
  `gl3_rat_twoAdic_nondiag_witness`: Weyl sharpness criterion and arithmetic witnesses.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial

open CategoryTheory Matrix Polynomial

/-! ### 1. Conjugation-Invariant Assignments and Universal Splitting Chern Classes -/

/-- Inner-conjugation invariance predicate on $\Phi : (\Gamma \to* \mathrm{GL}_n(R)) \to A$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def IsConjInvariantGLAssignment {Γ R A : Type*} [Monoid Γ] [CommRing R] {n : ℕ}
    (Φ : (Γ →* GL (Fin n) R) → A) : Prop :=
  ∀ (g : GL (Fin n) R) (ρ : Γ →* GL (Fin n) R),
    Φ ((MulAut.conj g).toMonoidHom.comp ρ) = Φ ρ

/-- Restriction of a $\mathrm{GL}_n(R)$ assignment along `diagonalTorusHom R n`
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def restrictGLAssignmentToTorus {Γ R A : Type*} [Monoid Γ] [CommRing R] {n : ℕ}
    (Φ : (Γ →* GL (Fin n) R) → A) (τ : Γ →* (Fin n → Rˣ)) : A :=
  Φ ((diagonalTorusHom R n).comp τ)

/-- Pointwise evaluation of `restrictGLAssignmentToTorus`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem restrictGLAssignmentToTorus_apply {Γ R A : Type*} [Monoid Γ] [CommRing R] {n : ℕ}
    (Φ : (Γ →* GL (Fin n) R) → A) (τ : Γ →* (Fin n → Rˣ)) :
    restrictGLAssignmentToTorus Φ τ = Φ ((diagonalTorusHom R n).comp τ) := rfl

/-- Weyl $S_n$-invariant $R_0$-subalgebra of torus assignments $(\Gamma \to* T_n(R)) \to A$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def weylInvariantTorusSubalgebra (R₀ Γ R A : Type*) [CommSemiring R₀] [Monoid Γ] [CommRing R]
    [CommSemiring A] [Algebra R₀ A] (n : ℕ) :
    Subalgebra R₀ ((Γ →* (Fin n → Rˣ)) → A) where
  carrier := {F | ∀ (w : Equiv.Perm (Fin n)) (τ : Γ →* (Fin n → Rˣ)),
    F ((torusWeylHom R n w).comp τ) = F τ}
  mul_mem' h₁ h₂ w τ := congrArg₂ (· * ·) (h₁ w τ) (h₂ w τ)
  one_mem' _ _ := rfl
  add_mem' h₁ h₂ w τ := congrArg₂ (· + ·) (h₁ w τ) (h₂ w τ)
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl

/-- Restriction of any inner-conjugation-invariant $\mathrm{GL}_n(R)$ assignment lands in
`weylInvariantTorusSubalgebra` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem restrictGLAssignmentToTorus_mem_weylInvariant {R₀ Γ R A : Type*} [CommSemiring R₀]
    [Monoid Γ] [CommRing R] [CommSemiring A] [Algebra R₀ A] {n : ℕ}
    {Φ : (Γ →* GL (Fin n) R) → A} (hΦ : IsConjInvariantGLAssignment Φ) :
    restrictGLAssignmentToTorus Φ ∈ weylInvariantTorusSubalgebra R₀ Γ R A n := by
  intro w τ
  rw [restrictGLAssignmentToTorus_apply, restrictGLAssignmentToTorus_apply]
  rw [← MonoidHom.comp_assoc, ← mulAutConj_weylPermHom_comp_diagonalTorusHom]
  rw [MonoidHom.comp_assoc]
  exact hΦ (weylPermHom R n w) ((diagonalTorusHom R n).comp τ)

/-- Equivariant Kummer line-bundle homomorphism $\kappa_1 : (\Gamma \to* R^\times) \to A$
(`\label{def:sc_simp_kummer_and_chern}`). -/
structure KummerLineHom (Γ : Type*) [Monoid Γ] (R : Type*) [CommRing R]
    (A : Type*) [CommSemiring A] where
  /-- Underlying assignment on multiplicative characters $\Gamma \to* R^\times$. -/
  toFun : (Γ →* Rˣ) → A
  /-- Trivial character maps to $0$. -/
  map_one' : toFun 1 = 0
  /-- Pointwise product of characters maps to cohomology sum. -/
  map_mul' : ∀ χ₁ χ₂ : Γ →* Rˣ, toFun (χ₁ * χ₂) = toFun χ₁ + toFun χ₂

namespace KummerLineHom

variable {Γ R A : Type*} [Monoid Γ] [CommRing R] [CommSemiring A]

instance instFunLike : FunLike (KummerLineHom Γ R A) (Γ →* Rˣ) A where
  coe := KummerLineHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `KummerLineHom` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[ext] theorem ext {κ₁ κ₂ : KummerLineHom Γ R A} (h : ∀ χ : Γ →* Rˣ, κ₁ χ = κ₂ χ) : κ₁ = κ₂ :=
  DFunLike.ext κ₁ κ₂ h

/-- `KummerLineHom` maps `1` to `0` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem map_one (κ₁ : KummerLineHom Γ R A) : κ₁ 1 = 0 := κ₁.map_one'

/-- `KummerLineHom` converts character multiplication into addition in `A`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem map_mul (κ₁ : KummerLineHom Γ R A) (χ₁ χ₂ : Γ →* Rˣ) :
    κ₁ (χ₁ * χ₂) = κ₁ χ₁ + κ₁ χ₂ := κ₁.map_mul' χ₁ χ₂

/-- `KummerLineHom` converts powers into scalar multiples
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem map_pow (κ₁ : KummerLineHom Γ R A) (χ : Γ →* Rˣ) (m : ℕ) :
    κ₁ (χ ^ m) = m • κ₁ χ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, ih, succ_nsmul]

/-- `KummerLineHom` converts finite products of characters into finite sums in `A`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem map_prod {ι : Type*} (κ₁ : KummerLineHom Γ R A) (s : Finset ι) (f : ι → (Γ →* Rˣ)) :
    κ₁ (∏ i ∈ s, f i) = ∑ i ∈ s, κ₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, map_mul, ih, Finset.sum_insert ha]

/-- `KummerLineHom` constructed by evaluating at $x \in \Gamma$ followed by $\varphi :
\mathrm{Additive}(R^\times) \to+ A$ (`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def ofAddHom (x : Γ) (φ : Additive Rˣ →+ A) : KummerLineHom Γ R A where
  toFun χ := φ (Additive.ofMul (χ x))
  map_one' := by simp
  map_mul' χ₁ χ₂ := by
    change φ (Additive.ofMul (χ₁ x * χ₂ x)) =
      φ (Additive.ofMul (χ₁ x)) + φ (Additive.ofMul (χ₂ x))
    rw [ofMul_mul, map_add]

/-- Evaluation of `KummerLineHom.ofAddHom` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem ofAddHom_apply (x : Γ) (φ : Additive Rˣ →+ A) (χ : Γ →* Rˣ) :
    ofAddHom x φ χ = φ (Additive.ofMul (χ x)) := rfl

/-- Contravariant pullback along a monoid homomorphism $\psi : \Gamma' \to* \Gamma$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def pullbackMonoid {Γ' : Type*} [Monoid Γ'] (ψ : Γ' →* Γ) (κ₁ : KummerLineHom Γ' R A) :
    KummerLineHom Γ R A where
  toFun χ := κ₁ (χ.comp ψ)
  map_one' := κ₁.map_one
  map_mul' χ₁ χ₂ := κ₁.map_mul (χ₁.comp ψ) (χ₂.comp ψ)

/-- Evaluation of `KummerLineHom.pullbackMonoid` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem pullbackMonoid_apply {Γ' : Type*} [Monoid Γ'] (ψ : Γ' →* Γ)
    (κ₁ : KummerLineHom Γ' R A) (χ : Γ →* Rˣ) :
    κ₁.pullbackMonoid ψ χ = κ₁ (χ.comp ψ) := rfl

/-- Contravariant pullback along a ring homomorphism $f : R \to+* S$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def pullbackRing {S : Type*} [CommRing S] (f : R →+* S) (κ₁ : KummerLineHom Γ S A) :
    KummerLineHom Γ R A where
  toFun χ := κ₁ ((Units.map f.toMonoidHom).comp χ)
  map_one' := by
    have h1 : (Units.map f.toMonoidHom).comp (1 : Γ →* Rˣ) = 1 := by
      ext
      simp
    rw [h1, map_one]
  map_mul' χ₁ χ₂ := by
    have hm : (Units.map f.toMonoidHom).comp (χ₁ * χ₂) =
        (Units.map f.toMonoidHom).comp χ₁ * (Units.map f.toMonoidHom).comp χ₂ := by
      ext
      simp
    rw [hm, map_mul]

/-- Evaluation of `KummerLineHom.pullbackRing` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem pullbackRing_apply {S : Type*} [CommRing S] (f : R →+* S)
    (κ₁ : KummerLineHom Γ S A) (χ : Γ →* Rˣ) :
    κ₁.pullbackRing f χ = κ₁ ((Units.map f.toMonoidHom).comp χ) := rfl

/-- Covariant postcomposition with a semiring homomorphism $g : A \to+* B$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def mapSemiring {B : Type*} [CommSemiring B] (g : A →+* B) (κ₁ : KummerLineHom Γ R A) :
    KummerLineHom Γ R B where
  toFun χ := g (κ₁ χ)
  map_one' := by rw [map_one, RingHom.map_zero]
  map_mul' χ₁ χ₂ := by rw [map_mul, RingHom.map_add]

/-- Evaluation of `KummerLineHom.mapSemiring` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem mapSemiring_apply {B : Type*} [CommSemiring B] (g : A →+* B)
    (κ₁ : KummerLineHom Γ R A) (χ : Γ →* Rˣ) :
    κ₁.mapSemiring g χ = g (κ₁ χ) := rfl

/-- Over a commutative ring $B$, `KummerLineHom` sends inverse characters to negatives
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem map_inv {B : Type*} [CommRing B]
    (κ₁ : KummerLineHom Γ R B) (χ : Γ →* Rˣ) :
    κ₁ χ⁻¹ = -κ₁ χ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_mul, inv_mul_cancel, map_one]

end KummerLineHom

/-- Coordinate character projection $\mathrm{pr}_j : T_n(R) \to* R^\times$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def torusCoordHom (R : Type*) [CommRing R] (n : ℕ) (j : Fin n) : (Fin n → Rˣ) →* Rˣ :=
  Pi.evalMonoidHom (fun _ ↦ Rˣ) j

/-- Evaluation of `torusCoordHom` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusCoordHom_apply (R : Type*) [CommRing R] (n : ℕ) (j : Fin n) (u : Fin n → Rˣ) :
    torusCoordHom R n j u = u j := rfl

variable {Γ R A : Type*} [Monoid Γ] [CommRing R] [CommSemiring A]

/-- Block-sum concatenation $u \boxplus v = (u \oplus v) \circ \mathrm{finSumFinEquiv}^{-1}$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def blockSumTorusChars {n m : ℕ} (u : Fin n → (Γ →* Rˣ)) (v : Fin m → (Γ →* Rˣ)) :
    Fin (n + m) → (Γ →* Rˣ) :=
  Sum.elim u v ∘ finSumFinEquiv.symm

/-- Rank-one stabilization $u \boxplus 1$ of a torus character tuple
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def stabilizeTorusChars {n : ℕ} (u : Fin n → (Γ →* Rˣ)) : Fin (n + 1) → (Γ →* Rˣ) :=
  blockSumTorusChars u 1

/-- Universal torus total Chern polynomial $c_t(\kappa_1, u) = \prod_j (1 + \kappa_1(u_j) t)$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
noncomputable def torusUniversalTotalChernPoly (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) : Polynomial A :=
  AlgebraicTopology.totalChernPoly (fun j ↦ κ₁ (u j))

/-- Universal $k$-th torus Chern class $c_k(\kappa_1, u) =
\mathrm{chernClass}(j \mapsto \kappa_1(u_j), k)$ (`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
noncomputable def torusUniversalChernClass (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) : A :=
  AlgebraicTopology.chernClass (fun j ↦ κ₁ (u j)) k

/-- Universal $k$-th Chern class of a torus representation $\tau : \Gamma \to* T_n(R)$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
noncomputable def torusRepChernClass (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n : ℕ}
    (τ : Γ →* (Fin n → Rˣ)) : A :=
  torusUniversalChernClass κ₁ k (fun j ↦ (torusCoordHom R n j).comp τ)

/-- Individual $i$-th coordinate root class $r_i(\kappa_1, u) = \kappa_1(u_i)$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def torusRootClass (κ₁ : KummerLineHom Γ R A) {n : ℕ} (i : Fin n)
    (u : Fin n → (Γ →* Rˣ)) : A :=
  κ₁ (u i)

/-- Evaluation of `torusRootClass` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusRootClass_apply (κ₁ : KummerLineHom Γ R A) {n : ℕ} (i : Fin n)
    (u : Fin n → (Γ →* Rˣ)) :
    torusRootClass κ₁ i u = κ₁ (u i) := rfl

/-- Individual $i$-th coordinate root class of $\tau : \Gamma \to* T_n(R)$
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def torusRepRootClass (κ₁ : KummerLineHom Γ R A) {n : ℕ} (i : Fin n)
    (τ : Γ →* (Fin n → Rˣ)) : A :=
  κ₁ ((torusCoordHom R n i).comp τ)

/-- Evaluation of `torusRepRootClass` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusRepRootClass_apply (κ₁ : KummerLineHom Γ R A) {n : ℕ} (i : Fin n)
    (τ : Γ →* (Fin n → Rˣ)) :
    torusRepRootClass κ₁ i τ = κ₁ ((torusCoordHom R n i).comp τ) := rfl

/-- Degree-$0$ normalization $c_0(\kappa_1, u) = 1$
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusUniversalChernClass_zero (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ 0 u = 1 :=
  AlgebraicTopology.chernClass_zero _

/-- Degree-$1$ trace formula $c_1(\kappa_1, u) = \sum_j \kappa_1(u_j)$
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem torusUniversalChernClass_one (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ 1 u = ∑ j : Fin n, κ₁ (u j) :=
  AlgebraicTopology.chernClass_one_eq_sum _

/-- Top-degree product formula $c_n(\kappa_1, u) = \prod_j \kappa_1(u_j)$
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem torusUniversalChernClass_top (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ n u = ∏ j : Fin n, κ₁ (u j) := by
  have hcard := AlgebraicTopology.chernClass_card (fun j ↦ κ₁ (u j))
  rw [Fintype.card_fin, AlgebraicTopology.topChernClass_def] at hcard
  exact hcard

/-- Vanishing above rank: $c_k(\kappa_1, u) = 0$ for $n < k$
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem torusUniversalChernClass_eq_zero_of_lt (κ₁ : KummerLineHom Γ R A) {n k : ℕ} (hk : n < k)
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ k u = 0 :=
  AlgebraicTopology.chernClass_eq_zero_of_card_lt _ (by simpa using hk)

/-- **Weyl conjugation invariance** of `torusUniversalChernClass`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem torusUniversalChernClass_weylConj (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ k (u ∘ ⇑w⁻¹) = torusUniversalChernClass κ₁ k u :=
  AlgebraicTopology.chernClass_comp_equiv w⁻¹ (fun j ↦ κ₁ (u j)) k

/-- **Weyl conjugation invariance** of `torusRepChernClass`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusRepChernClass_weylConj (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n : ℕ}
    (w : Equiv.Perm (Fin n)) (τ : Γ →* (Fin n → Rˣ)) :
    torusRepChernClass κ₁ k ((torusWeylHom R n w).comp τ) = torusRepChernClass κ₁ k τ := by
  change torusUniversalChernClass κ₁ k (fun j ↦ (torusCoordHom R n j).comp
      ((torusWeylHom R n w).comp τ)) =
    torusUniversalChernClass κ₁ k (fun j ↦ (torusCoordHom R n j).comp τ)
  have hcoord : (fun j : Fin n ↦ (torusCoordHom R n j).comp ((torusWeylHom R n w).comp τ)) =
      (fun j : Fin n ↦ (torusCoordHom R n j).comp τ) ∘ ⇑w⁻¹ := by
    funext j
    ext x
    rfl
  rw [hcoord, torusUniversalChernClass_weylConj]

/-- Compatibility of `blockDirectSumHom` with `blockSumTorusChars`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem blockDirectSumHom_comp_split {n m : ℕ} (u : Fin n → (Γ →* Rˣ)) (v : Fin m → (Γ →* Rˣ)) :
    (blockDirectSumHom R n m).comp
        (((diagonalTorusHom R n).comp (MonoidHom.pi u)).prod
          ((diagonalTorusHom R m).comp (MonoidHom.pi v))) =
      (diagonalTorusHom R (n + m)).comp (MonoidHom.pi (blockSumTorusChars u v)) := by
  ext x : 1
  simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, blockDirectSumHom_diagonalTorusHom]
  congr 1
  funext i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with j | j
  · simp [blockSumTorusChars]
  · simp [blockSumTorusChars]

/-- **Whitney product formula** for `torusUniversalTotalChernPoly`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusUniversalTotalChernPoly_blockSum (κ₁ : KummerLineHom Γ R A) {n m : ℕ}
    (u : Fin n → (Γ →* Rˣ)) (v : Fin m → (Γ →* Rˣ)) :
    torusUniversalTotalChernPoly κ₁ (blockSumTorusChars u v) =
      torusUniversalTotalChernPoly κ₁ u * torusUniversalTotalChernPoly κ₁ v := by
  change AlgebraicTopology.totalChernPoly (fun j ↦ κ₁ ((Sum.elim u v ∘ finSumFinEquiv.symm) j)) =
    AlgebraicTopology.totalChernPoly (fun i ↦ κ₁ (u i)) *
      AlgebraicTopology.totalChernPoly (fun i ↦ κ₁ (v i))
  have hcomp : (fun j : Fin (n + m) ↦ κ₁ ((Sum.elim u v ∘ finSumFinEquiv.symm) j)) =
      Sum.elim (fun i ↦ κ₁ (u i)) (fun i ↦ κ₁ (v i)) ∘ finSumFinEquiv.symm := by
    funext j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with i | i
    · simp
    · simp
  rw [hcomp, AlgebraicTopology.totalChernPoly_comp_equiv]
  exact AlgebraicTopology.totalChernPoly_sumElim _ _

/-- **Whitney sum Cauchy convolution formula** for `torusUniversalChernClass`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem torusUniversalChernClass_blockSum (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n m : ℕ}
    (u : Fin n → (Γ →* Rˣ)) (v : Fin m → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ k (blockSumTorusChars u v) =
      ∑ p ∈ Finset.antidiagonal k,
        torusUniversalChernClass κ₁ p.1 u * torusUniversalChernClass κ₁ p.2 v := by
  change (torusUniversalTotalChernPoly κ₁ (blockSumTorusChars u v)).coeff k = _
  rw [torusUniversalTotalChernPoly_blockSum, coeff_mul]
  rfl

/-- Compatibility of `stabilizeGLHom` with `stabilizeTorusChars`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem stabilizeGLHom_comp_split {n : ℕ} (u : Fin n → (Γ →* Rˣ)) :
    (stabilizeGLHom R n).comp ((diagonalTorusHom R n).comp (MonoidHom.pi u)) =
      (diagonalTorusHom R (n + 1)).comp (MonoidHom.pi (stabilizeTorusChars u)) := by
  have h1 : (diagonalTorusHom R 1).comp (MonoidHom.pi (1 : Fin 1 → (Γ →* Rˣ))) = 1 := by
    ext x : 1
    have hx : MonoidHom.pi (1 : Fin 1 → (Γ →* Rˣ)) x = 1 := rfl
    rw [MonoidHom.comp_apply, hx, map_one]
    rfl
  change (blockDirectSumHom R n 1).comp
      (((diagonalTorusHom R n).comp (MonoidHom.pi u)).prod 1) =
    (diagonalTorusHom R (n + 1)).comp (MonoidHom.pi (blockSumTorusChars u 1))
  rw [← h1]
  exact blockDirectSumHom_comp_split u 1

/-- **Stabilization invariance** of `torusUniversalTotalChernPoly`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusUniversalTotalChernPoly_stabilize (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalTotalChernPoly κ₁ (stabilizeTorusChars u) =
      torusUniversalTotalChernPoly κ₁ u := by
  change torusUniversalTotalChernPoly κ₁ (blockSumTorusChars u 1) = _
  rw [torusUniversalTotalChernPoly_blockSum]
  have hzero : torusUniversalTotalChernPoly κ₁ (1 : Fin 1 → (Γ →* Rˣ)) = 1 := by
    change AlgebraicTopology.totalChernPoly (fun j : Fin 1 ↦ κ₁ ((1 : Fin 1 → (Γ →* Rˣ)) j)) = 1
    have h0 : (fun j : Fin 1 ↦ κ₁ ((1 : Fin 1 → (Γ →* Rˣ)) j)) = 0 := funext fun _ ↦ κ₁.map_one
    rw [h0, AlgebraicTopology.totalChernPoly_zero]
  rw [hzero, mul_one]

/-- **Stabilization invariance** of `torusUniversalChernClass`
(`\label{thm:sc_simp_torus_chern_calculus}`). -/
@[simp] theorem torusUniversalChernClass_stabilize (κ₁ : KummerLineHom Γ R A) (k : ℕ) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    torusUniversalChernClass κ₁ k (stabilizeTorusChars u) =
      torusUniversalChernClass κ₁ k u :=
  congrArg (fun p ↦ p.coeff k) (torusUniversalTotalChernPoly_stabilize κ₁ u)

/-- **Splitting uniqueness theorem**: rank-$0$/$1$ Kummer normalization and Whitney convolution
uniquely characterize `torusUniversalChernClass` (`\label{thm:sc_simp_torus_chern_calculus}`). -/
theorem eq_torusUniversalChernClass_of_whitney_norm (κ₁ : KummerLineHom Γ R A)
    (C : ∀ n : ℕ, (Fin n → (Γ →* Rˣ)) → ℕ → A)
    (h0_zero : ∀ u : Fin 0 → (Γ →* Rˣ), C 0 u 0 = 1)
    (h0_succ : ∀ (u : Fin 0 → (Γ →* Rˣ)) (k : ℕ), C 0 u (k + 1) = 0)
    (h1_zero : ∀ u : Fin 1 → (Γ →* Rˣ), C 1 u 0 = 1)
    (h1_one : ∀ u : Fin 1 → (Γ →* Rˣ), C 1 u 1 = κ₁ (u 0))
    (h1_ge : ∀ (u : Fin 1 → (Γ →* Rˣ)) (k : ℕ), C 1 u (k + 2) = 0)
    (hwhitney : ∀ (n m : ℕ) (u : Fin n → (Γ →* Rˣ)) (v : Fin m → (Γ →* Rˣ)) (k : ℕ),
      C (n + m) (blockSumTorusChars u v) k =
        ∑ p ∈ Finset.antidiagonal k, C n u p.1 * C m v p.2) :
    ∀ (n : ℕ) (u : Fin n → (Γ →* Rˣ)) (k : ℕ),
      C n u k = torusUniversalChernClass κ₁ k u := by
  intro n
  induction n with
  | zero =>
    intro u k
    cases k with
    | zero => rw [h0_zero, torusUniversalChernClass_zero]
    | succ k => rw [h0_succ, torusUniversalChernClass_eq_zero_of_lt κ₁ (Nat.zero_lt_succ k) u]
  | succ n ih =>
    intro u k
    let uInit : Fin n → (Γ →* Rˣ) := fun i ↦ u (finSumFinEquiv (Sum.inl i))
    let uLast : Fin 1 → (Γ →* Rˣ) := fun j ↦ u (finSumFinEquiv (Sum.inr j))
    have hsplit : u = blockSumTorusChars uInit uLast := by
      funext i
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      rcases s with i | j
      · simp [blockSumTorusChars, uInit]
      · simp [blockSumTorusChars, uLast]
    have h1_all : ∀ (v : Fin 1 → (Γ →* Rˣ)) (m : ℕ),
        C 1 v m = torusUniversalChernClass κ₁ m v := by
      intro v m
      rcases m with _ | _ | m
      · rw [h1_zero, torusUniversalChernClass_zero]
      · rw [h1_one, torusUniversalChernClass_one, Fin.sum_univ_one]
      · rw [h1_ge, torusUniversalChernClass_eq_zero_of_lt κ₁ (by omega) v]
    rw [hsplit, hwhitney, torusUniversalChernClass_blockSum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih uInit p.1, h1_all uLast p.2]

/-! ### 2. Global First Chern Class and Special/Elementary Vanishing Laws -/

/-- Global first Chern class $c_1^{\mathrm{gl}}(\kappa_1, \rho) = \kappa_1(\det \circ \rho)$ on
$\rho : \Gamma \to* \mathrm{GL}_n(R)$ (`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
def globalFirstChernClass (κ₁ : KummerLineHom Γ R A) {n : ℕ} (ρ : Γ →* GL (Fin n) R) : A :=
  κ₁ (GeneralLinearGroup.det.comp ρ)

/-- Stable first Chern class on `TauCeti.StableGeneralLinearGroup R`
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
noncomputable def stableFirstChernClass (κ₁ : KummerLineHom Γ R A)
    (ρ : Γ →* TauCeti.StableGeneralLinearGroup R) : A :=
  κ₁ ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R).comp ρ)

/-- Algebraic $K_1$ first Chern class on `TauCeti.AlgebraicK1 R`
(`\label{def:sc_simp_kummer_and_chern}`). -/
@[expose]
noncomputable def k1FirstChernClass (κ₁ : KummerLineHom Γ R A) (ρ : Γ →* TauCeti.AlgebraicK1 R) :
    A :=
  κ₁ ((PaperLib.Algebra.KTheory.AlgebraicK1.det R).comp ρ)

/-- Inner-conjugation invariance of `globalFirstChernClass`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
theorem globalFirstChernClass_conj (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (g : GL (Fin n) R) (ρ : Γ →* GL (Fin n) R) :
    globalFirstChernClass κ₁ ((MulAut.conj g).toMonoidHom.comp ρ) =
      globalFirstChernClass κ₁ ρ := by
  change κ₁ (GeneralLinearGroup.det.comp ((MulAut.conj g).toMonoidHom.comp ρ)) =
    κ₁ (GeneralLinearGroup.det.comp ρ)
  congr 1
  ext x : 1
  change GeneralLinearGroup.det (g * ρ x * g⁻¹) = GeneralLinearGroup.det (ρ x)
  rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det g), mul_assoc]
  rw [mul_inv_cancel, mul_one]

/-- `globalFirstChernClass κ₁` satisfies `IsConjInvariantGLAssignment`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
theorem isConjInvariantGLAssignment_globalFirstChernClass (κ₁ : KummerLineHom Γ R A) (n : ℕ) :
    IsConjInvariantGLAssignment (globalFirstChernClass κ₁ (n := n)) :=
  fun g ρ ↦ globalFirstChernClass_conj κ₁ g ρ

/-- **Torus restriction agreement**: `globalFirstChernClass` on split representations equals
`torusUniversalChernClass κ₁ 1 u` (`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_diagonalTorusHom (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (u : Fin n → (Γ →* Rˣ)) :
    globalFirstChernClass κ₁ ((diagonalTorusHom R n).comp (MonoidHom.pi u)) =
      torusUniversalChernClass κ₁ 1 u := by
  rw [torusUniversalChernClass_one]
  have hdet : GeneralLinearGroup.det.comp ((diagonalTorusHom R n).comp (MonoidHom.pi u)) =
      ∏ j : Fin n, u j := by
    ext x : 1
    simp
  change κ₁ (GeneralLinearGroup.det.comp ((diagonalTorusHom R n).comp (MonoidHom.pi u))) = _
  rw [hdet, κ₁.map_prod]

/-- Agreement of `restrictGLAssignmentToTorus (globalFirstChernClass κ₁)` with
`torusRepChernClass κ₁ 1` (`\label{thm:sc_simp_global_first_chern_det}`). -/
theorem globalFirstChernClass_torusRep (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (τ : Γ →* (Fin n → Rˣ)) :
    restrictGLAssignmentToTorus (globalFirstChernClass κ₁) τ = torusRepChernClass κ₁ 1 τ := by
  rw [restrictGLAssignmentToTorus_apply]
  have hpi : MonoidHom.pi (fun j : Fin n ↦ (torusCoordHom R n j).comp τ) = τ := by
    ext x j
    rfl
  change globalFirstChernClass κ₁ ((diagonalTorusHom R n).comp τ) =
    torusUniversalChernClass κ₁ 1 (fun j ↦ (torusCoordHom R n j).comp τ)
  rw [← globalFirstChernClass_diagonalTorusHom, hpi]

/-- **Whitney additivity** of `globalFirstChernClass` across `blockDirectSumHom`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_blockDirectSumHom (κ₁ : KummerLineHom Γ R A) {n m : ℕ}
    (ρ₁ : Γ →* GL (Fin n) R) (ρ₂ : Γ →* GL (Fin m) R) :
    globalFirstChernClass κ₁ ((blockDirectSumHom R n m).comp (ρ₁.prod ρ₂)) =
      globalFirstChernClass κ₁ ρ₁ + globalFirstChernClass κ₁ ρ₂ := by
  have hdet : GeneralLinearGroup.det.comp ((blockDirectSumHom R n m).comp (ρ₁.prod ρ₂)) =
      GeneralLinearGroup.det.comp ρ₁ * GeneralLinearGroup.det.comp ρ₂ := by
    ext x : 1
    simp
  change κ₁ (GeneralLinearGroup.det.comp ((blockDirectSumHom R n m).comp (ρ₁.prod ρ₂))) = _
  rw [hdet, κ₁.map_mul]
  rfl

/-- **Stabilization invariance** of `globalFirstChernClass` along `stabilizeGLHom`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_stabilizeGLHom (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (ρ : Γ →* GL (Fin n) R) :
    globalFirstChernClass κ₁ ((stabilizeGLHom R n).comp ρ) = globalFirstChernClass κ₁ ρ := by
  change κ₁ (GeneralLinearGroup.det.comp ((stabilizeGLHom R n).comp ρ)) =
    κ₁ (GeneralLinearGroup.det.comp ρ)
  congr 1
  ext x : 1
  simp

/-- Compatibility of `stableFirstChernClass` with finite-rank `globalFirstChernClass`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem stableFirstChernClass_of (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (ρ : Γ →* GL (Fin n) R) :
    stableFirstChernClass κ₁ ((TauCeti.StableGeneralLinearGroup.of R n).comp ρ) =
      globalFirstChernClass κ₁ ρ := by
  change κ₁ ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.det R).comp
      ((TauCeti.StableGeneralLinearGroup.of R n).comp ρ)) =
    κ₁ (GeneralLinearGroup.det.comp ρ)
  congr 1
  ext x : 1
  simp

/-- Compatibility of `k1FirstChernClass` with finite-rank `globalFirstChernClass`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem k1FirstChernClass_mk (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (ρ : Γ →* GL (Fin n) R) :
    k1FirstChernClass κ₁ ((TauCeti.AlgebraicK1.mk R n).comp ρ) =
      globalFirstChernClass κ₁ ρ := by
  change κ₁ ((PaperLib.Algebra.KTheory.AlgebraicK1.det R).comp
      ((TauCeti.AlgebraicK1.mk R n).comp ρ)) =
    κ₁ (GeneralLinearGroup.det.comp ρ)
  congr 1
  ext x : 1
  simp

/-- **Vanishing on $\mathrm{SL}_n(R)$** (`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_specialLinearGroup (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (σ : Γ →* SpecialLinearGroup (Fin n) R) :
    globalFirstChernClass κ₁ (SpecialLinearGroup.toGL.comp σ) = 0 := by
  have hdet : GeneralLinearGroup.det.comp (SpecialLinearGroup.toGL.comp σ) = 1 := by
    ext x
    simp
  change κ₁ (GeneralLinearGroup.det.comp (SpecialLinearGroup.toGL.comp σ)) = 0
  rw [hdet, κ₁.map_one]

/-- Universal vanishing of `globalFirstChernClass` on `SpecialLinearGroup.toGL`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_toGL {n : ℕ}
    (κ₁ : KummerLineHom (SpecialLinearGroup (Fin n) R) R A) :
    globalFirstChernClass κ₁ SpecialLinearGroup.toGL = 0 := by
  simpa using globalFirstChernClass_specialLinearGroup κ₁
    (MonoidHom.id (SpecialLinearGroup (Fin n) R))

/-- Every matrix in `TauCeti.elementarySubgroup (Fin n) R` has determinant $1$
(`\label{thm:sc_simp_global_first_chern_det}`). -/
theorem det_eq_one_of_mem_elementarySubgroup {n : ℕ} {g : GL (Fin n) R}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin n) R) :
    GeneralLinearGroup.det g = 1 := by
  have hle : TauCeti.elementarySubgroup (Fin n) R ≤ GeneralLinearGroup.det.ker := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij a
    rw [MonoidHom.mem_ker]
    exact TauCeti.det_transvectionUnit hij a
  exact MonoidHom.mem_ker.mp (hle hg)

/-- **Vanishing on $E_n(R)$** (`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_elementarySubgroup (κ₁ : KummerLineHom Γ R A) {n : ℕ}
    (ε : Γ →* TauCeti.elementarySubgroup (Fin n) R) :
    globalFirstChernClass κ₁ ((TauCeti.elementarySubgroup (Fin n) R).subtype.comp ε) = 0 := by
  have hdet : GeneralLinearGroup.det.comp
      ((TauCeti.elementarySubgroup (Fin n) R).subtype.comp ε) = 1 := by
    ext x : 1
    exact det_eq_one_of_mem_elementarySubgroup (ε x).property
  change κ₁ (GeneralLinearGroup.det.comp
    ((TauCeti.elementarySubgroup (Fin n) R).subtype.comp ε)) = 0
  rw [hdet, κ₁.map_one]

/-- Universal vanishing on `(TauCeti.elementarySubgroup (Fin n) R).subtype`
(`\label{thm:sc_simp_global_first_chern_det}`). -/
@[simp] theorem globalFirstChernClass_elementarySubtype {n : ℕ}
    (κ₁ : KummerLineHom (TauCeti.elementarySubgroup (Fin n) R) R A) :
    globalFirstChernClass κ₁ (TauCeti.elementarySubgroup (Fin n) R).subtype = 0 := by
  simpa using globalFirstChernClass_elementarySubgroup κ₁
    (MonoidHom.id (TauCeti.elementarySubgroup (Fin n) R))

/-! ### 3. Weyl Sharpness Criterion and Concrete Arithmetic Witnesses -/

/-- Action of $\mathrm{swap}(0, 1) \in S_2$ on the zeroth root class of $(\chi, 1)$ gives $0$
(`\label{thm:sc_simp_weyl_sharpness_obstruction}`). -/
theorem torusRootClass_swap_zero
    (κ₁ : KummerLineHom Γ R A) (χ : Γ →* Rˣ) :
    torusRootClass κ₁ (0 : Fin 2) (![χ, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹) = 0 := by
  rw [torusRootClass_apply]
  have hswap : (![χ, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹) 0 = 1 := rfl
  rw [hswap, κ₁.map_one]

/-- **Coordinate root non-invariance**: if $\kappa_1(\chi) \neq 0$, $r_0(\kappa_1, -)$ differs
before and after $\mathrm{swap}(0, 1) \in S_2$
(`\label{thm:sc_simp_weyl_sharpness_obstruction}`). -/
theorem torusRootClass_swap_ne_self (κ₁ : KummerLineHom Γ R A) {χ : Γ →* Rˣ} (hχ : κ₁ χ ≠ 0) :
    torusRootClass κ₁ (0 : Fin 2) (![χ, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)⁻¹) ≠
      torusRootClass κ₁ (0 : Fin 2) ![χ, 1] := by
  rw [torusRootClass_swap_zero, torusRootClass_apply]
  exact hχ.symm

/-- **Exact Weyl sharpness criterion**: $r_0^{\mathrm{rep}}(\kappa_1, -)$ extends to an
inner-conjugation-invariant assignment on $\mathrm{GL}_2(R)$ if and only if $\kappa_1 = 0$
(`\label{thm:sc_simp_weyl_sharpness_obstruction}`). -/
theorem exists_conjInvariant_extension_torusRepRootClass_iff (κ₁ : KummerLineHom Γ R A) :
    (∃ Φ : (Γ →* GL (Fin 2) R) → A,
        IsConjInvariantGLAssignment Φ ∧
          ∀ τ : Γ →* (Fin 2 → Rˣ),
            Φ ((diagonalTorusHom R 2).comp τ) = torusRepRootClass κ₁ (0 : Fin 2) τ) ↔
      ∀ χ : Γ →* Rˣ, κ₁ χ = 0 := by
  constructor
  · rintro ⟨Φ, hΦ, hres⟩ χ
    let τ : Γ →* (Fin 2 → Rˣ) := MonoidHom.pi ![χ, 1]
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hweyl := restrictGLAssignmentToTorus_mem_weylInvariant (R₀ := ℕ) hΦ s τ
    rw [restrictGLAssignmentToTorus_apply, restrictGLAssignmentToTorus_apply] at hweyl
    rw [hres, hres, torusRepRootClass_apply, torusRepRootClass_apply] at hweyl
    have hleft : (torusCoordHom R 2 0).comp ((torusWeylHom R 2 s).comp τ) = 1 := by
      ext x
      rfl
    have hright : (torusCoordHom R 2 0).comp τ = χ := by
      ext x
      rfl
    rw [hleft, hright, κ₁.map_one] at hweyl
    exact hweyl.symm
  · intro hzero
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun τ ↦ ?_⟩
    rw [torusRepRootClass_apply, hzero]

/-- **Sharpness obstruction**: whenever $\exists \chi, \kappa_1(\chi) \neq 0$, the zeroth
coordinate root class on $T_2(R)$ admits no inner-conjugation-invariant extension to
$\mathrm{GL}_2(R)$ (`\label{thm:sc_simp_weyl_sharpness_obstruction}`). -/
theorem torusRepRootClass_obstruction (κ₁ : KummerLineHom Γ R A)
    (hκ : ∃ χ : Γ →* Rˣ, κ₁ χ ≠ 0) :
    ¬ ∃ Φ : (Γ →* GL (Fin 2) R) → A,
        IsConjInvariantGLAssignment Φ ∧
          ∀ τ : Γ →* (Fin 2 → Rˣ),
            Φ ((diagonalTorusHom R 2).comp τ) = torusRepRootClass κ₁ (0 : Fin 2) τ := by
  rw [exists_conjInvariant_extension_torusRepRootClass_iff]
  rintro hzero
  obtain ⟨χ, hχ⟩ := hκ
  exact hχ (hzero χ)

/-! #### Concrete Kummer Characters, Arithmetic Witnesses, and Cohomological Sharpness -/

/-- Cyclic representation $\mathrm{Multiplicative}\,\mathbb{Z} \to* G$ sending $m \mapsto g^m$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[expose]
def zpowChar {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun m := g ^ Multiplicative.toAdd m
  map_one' := zpow_zero g
  map_mul' x y := by rw [toAdd_mul, _root_.zpow_add]

/-- Postcomposition of `zpowChar g` with a group homomorphism $\varphi : G \to* H$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[simp] theorem comp_zpowChar {G H : Type*} [Group G] [Group H] (φ : G →* H) (g : G) :
    φ.comp (zpowChar g) = zpowChar (φ g) := by
  apply MonoidHom.ext
  intro m
  exact map_zpow φ g (Multiplicative.toAdd m)

/-- Concrete $p$-adic valuation Kummer character on $\mathbb{Q}^\times$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[expose]
noncomputable def ratPadicKummerHom (p : ℕ) (hp : p.Prime) :
    KummerLineHom (Multiplicative ℤ) ℚ ℤ :=
  have _ : Fact p.Prime := ⟨hp⟩
  KummerLineHom.ofAddHom (Multiplicative.ofAdd (1 : ℤ))
    { toFun u := padicValRat p ((Additive.toMul u : ℚˣ) : ℚ)
      map_zero' := by simp
      map_add' u v := by
        change padicValRat p (((Additive.toMul u : ℚˣ) : ℚ) * ((Additive.toMul v : ℚˣ) : ℚ)) =
          padicValRat p ((Additive.toMul u : ℚˣ) : ℚ) +
            padicValRat p ((Additive.toMul v : ℚˣ) : ℚ)
        exact padicValRat.mul (Additive.toMul u).ne_zero (Additive.toMul v).ne_zero }

/-- Evaluation of `ratPadicKummerHom` on `zpowChar u`
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[simp] theorem ratPadicKummerHom_zpowChar (p : ℕ) (hp : p.Prime) (u : ℚˣ) :
    ratPadicKummerHom p hp (zpowChar u) = padicValRat p (u : ℚ) := by
  change padicValRat p (((u ^ (1 : ℤ) : ℚˣ) : ℚ)) = padicValRat p (u : ℚ)
  rw [zpow_one]

/-- Concrete $3$-adic Kummer character on $\mathbb{Z}[1/3] = \mathrm{Localization.Away}\,(3 :
\mathbb{Z})$ (`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[expose]
noncomputable def zInv3ThreeAdicKummerHom :
    KummerLineHom (Multiplicative ℤ) (Localization.Away (3 : ℤ)) ℤ :=
  (ratPadicKummerHom 3 (by decide)).pullbackRing zInv3ToRat

/-- Evaluation of `zInv3ThreeAdicKummerHom` on powers of `zInv3ThreeUnit`
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
@[simp] theorem zInv3ThreeAdicKummerHom_three_pow (m : ℕ) :
    zInv3ThreeAdicKummerHom (zpowChar (zInv3ThreeUnit ^ m)) = (m : ℤ) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide)
  rw [zInv3ThreeAdicKummerHom, KummerLineHom.pullbackRing_apply, comp_zpowChar]
  rw [ratPadicKummerHom_zpowChar]
  simp only [map_pow, Units.val_pow_eq_pow_val, map_zInv3ThreeUnit, padicValRat.pow, h3, mul_one]

/-- **Concrete Witness 1 on $\mathrm{GL}_2(\mathbb{Z}[1/3])$**: split representation $(3, 9)$ has
$3$-adic Chern classes $(c_1, c_2) = (3, 2)$ preserved under Weyl swap
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
private theorem gl2_zInv3_chern_witness :
    torusUniversalChernClass zInv3ThreeAdicKummerHom 1
        ![zpowChar (zInv3ThreeUnit ^ 1), zpowChar (zInv3ThreeUnit ^ 2)] = 3 ∧
      torusUniversalChernClass zInv3ThreeAdicKummerHom 2
        ![zpowChar (zInv3ThreeUnit ^ 1), zpowChar (zInv3ThreeUnit ^ 2)] = 2 ∧
      torusUniversalChernClass zInv3ThreeAdicKummerHom 2
        (![zpowChar (zInv3ThreeUnit ^ 1), zpowChar (zInv3ThreeUnit ^ 2)] ∘
          ⇑(Equiv.swap 0 1)⁻¹) = 2 := by
  have hc1 : torusUniversalChernClass zInv3ThreeAdicKummerHom 1
      ![zpowChar (zInv3ThreeUnit ^ 1), zpowChar (zInv3ThreeUnit ^ 2)] = 3 := by
    rw [torusUniversalChernClass_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Matrix.cons_val_fin_one, zInv3ThreeAdicKummerHom_three_pow 1]
    rw [zInv3ThreeAdicKummerHom_three_pow 2]
    norm_num
  have hc2 : torusUniversalChernClass zInv3ThreeAdicKummerHom 2
      ![zpowChar (zInv3ThreeUnit ^ 1), zpowChar (zInv3ThreeUnit ^ 2)] = 2 := by
    rw [torusUniversalChernClass_top, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Matrix.cons_val_fin_one, zInv3ThreeAdicKummerHom_three_pow 1]
    rw [zInv3ThreeAdicKummerHom_three_pow 2]
    norm_num
  refine ⟨hc1, hc2, ?_⟩
  rw [torusUniversalChernClass_weylConj]
  exact hc2

/-- **Concrete Witness 2 on $\mathrm{GL}_2(\mathbb{Z}[1/3])$**: non-diagonal matrix
$\mathrm{diag}(3, 9)\cdot E_{01}(1)$ has nonzero $(0,1)$-entry, global $c_1 = 3$, and $K_1$ first
Chern class $3$, while $E_{01}(1)$ has global $c_1 = 0$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
private theorem gl2_zInv3_nondiag_firstChern_witness :
    ∃ (M E : GL (Fin 2) (Localization.Away (3 : ℤ))),
      (M : Matrix (Fin 2) (Fin 2) (Localization.Away (3 : ℤ))) 0 1 ≠ 0 ∧
        globalFirstChernClass zInv3ThreeAdicKummerHom (zpowChar M) = 3 ∧
        k1FirstChernClass zInv3ThreeAdicKummerHom
          ((TauCeti.AlgebraicK1.mk (Localization.Away (3 : ℤ)) 2).comp (zpowChar M)) = 3 ∧
        globalFirstChernClass zInv3ThreeAdicKummerHom (zpowChar E) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let E := TauCeti.transvectionUnit (A := Localization.Away (3 : ℤ)) h01 1
  let D := diagonalTorusHom (Localization.Away (3 : ℤ)) 2 ![zInv3ThreeUnit ^ 1, zInv3ThreeUnit ^ 2]
  have hdet : GeneralLinearGroup.det (D * E) = zInv3ThreeUnit ^ 3 := by
    rw [map_mul, TauCeti.det_transvectionUnit, mul_one, det_diagonalTorusHom, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    group
  refine ⟨D * E, E, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hq := congrArg zInv3ToRat h0
    have hentry : ((D * E : GL (Fin 2) (Localization.Away (3 : ℤ))) :
        Matrix (Fin 2) (Fin 2) (Localization.Away (3 : ℤ))) 0 1 =
        (zInv3ThreeUnit : Localization.Away (3 : ℤ)) := by
      simp [D, E, TauCeti.coe_transvectionUnit, Matrix.diagonal_mul, Matrix.transvection, h01]
    rw [hentry, map_zero, zInv3ToRat_threeUnit] at hq
    norm_num at hq
  · change zInv3ThreeAdicKummerHom (GeneralLinearGroup.det.comp (zpowChar (D * E))) = 3
    rw [comp_zpowChar, hdet, zInv3ThreeAdicKummerHom_three_pow]
    rfl
  · rw [k1FirstChernClass_mk]
    change zInv3ThreeAdicKummerHom (GeneralLinearGroup.det.comp (zpowChar (D * E))) = 3
    rw [comp_zpowChar, hdet, zInv3ThreeAdicKummerHom_three_pow]
    rfl
  · change zInv3ThreeAdicKummerHom (GeneralLinearGroup.det.comp (zpowChar E)) = 0
    rw [comp_zpowChar, TauCeti.det_transvectionUnit]
    have h1 : zpowChar (1 : (Localization.Away (3 : ℤ))ˣ) = 1 := by
      apply MonoidHom.ext
      intro m
      exact one_zpow (Multiplicative.toAdd m)
    rw [h1, KummerLineHom.map_one]

/-- **Concrete Obstruction Witness on $\mathrm{GL}_2(\mathbb{Z}[1/3])$**: the $3$-adic zeroth
root class on $T_2(\mathbb{Z}[1/3])$ admits no conjugation-invariant extension to
$\mathrm{GL}_2(\mathbb{Z}[1/3])$ (`\label{prop:sc_simp_arithmetic_witnesses}`). -/
private theorem gl2_zInv3_root_obstruction_witness :
    ¬ ∃ Φ : (Multiplicative ℤ →* GL (Fin 2) (Localization.Away (3 : ℤ))) → ℤ,
        IsConjInvariantGLAssignment Φ ∧
          ∀ τ : Multiplicative ℤ →* (Fin 2 → (Localization.Away (3 : ℤ))ˣ),
            Φ ((diagonalTorusHom (Localization.Away (3 : ℤ)) 2).comp τ) =
              torusRepRootClass zInv3ThreeAdicKummerHom (0 : Fin 2) τ := by
  refine torusRepRootClass_obstruction zInv3ThreeAdicKummerHom ⟨zpowChar (zInv3ThreeUnit ^ 1), ?_⟩
  rw [zInv3ThreeAdicKummerHom_three_pow]
  decide

/-- **Group-Cohomological Sharpness on $\mathrm{GL}_2(\mathbb{Z}[1/3])$**: for any
characteristic-zero coefficient ring $k$, there exist coordinate classes $\xi_0, \xi_1 \in
H^1(T_2(\mathbb{Z}[1/3]), k)$ swapped by $\mathrm{swap}(0, 1)$ with $\xi_0 \neq \xi_1$, $\xi_0
\notin H^1(T_2, k)^{S_2}$, $\xi_0 \notin \mathrm{im}(\iota_2^*)$, $\xi_0 + \xi_1 \neq 0$, and
$\xi_0 + \xi_1 \in \mathrm{im}(\iota_2^*)$ (`\label{prop:sc_simp_arithmetic_witnesses}`). -/
theorem gl2_zInv3_groupCohomology_sharpness (k : Type) [CommRing k] [CharZero k] :
    ∃ ξ₀ ξ₁ : groupCohomology (Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k) 1,
      (groupCohomology.map (torusWeylHom (Localization.Away (3 : ℤ)) 2 (Equiv.swap 0 1))
          (A := Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)
          (B := Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)
          (𝟙 (Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)) 1).hom ξ₀ = ξ₁ ∧
        ξ₀ ≠ ξ₁ ∧
        ξ₀ ∉ weylInvariantGroupCohomology k (Localization.Away (3 : ℤ)) k 2 1 ∧
        ξ₀ ∉ Set.range (groupCohomology.map (diagonalTorusHom (Localization.Away (3 : ℤ)) 2)
          (A := Rep.trivial k (GL (Fin 2) (Localization.Away (3 : ℤ))) k)
          (B := Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)
          (𝟙 (Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)) 1).hom ∧
        ξ₀ + ξ₁ ≠ 0 ∧
        ξ₀ + ξ₁ ∈ Set.range (groupCohomology.map (diagonalTorusHom (Localization.Away (3 : ℤ)) 2)
          (A := Rep.trivial k (GL (Fin 2) (Localization.Away (3 : ℤ))) k)
          (B := Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)
          (𝟙 (Rep.trivial k (Fin 2 → (Localization.Away (3 : ℤ))ˣ) k)) 1).hom := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let R := Localization.Away (3 : ℤ)
  let T := Fin 2 → Rˣ
  let G := GL (Fin 2) R
  let v3 : Additive Rˣ →+ k :=
    { toFun u :=
        ((padicValRat 3 ((Units.map zInv3ToRat.toMonoidHom (Additive.toMul u) : ℚˣ) : ℚ) : ℤ) : k)
      map_zero' := by simp
      map_add' u v := by
        have hm : padicValRat 3
            (((Units.map zInv3ToRat.toMonoidHom (Additive.toMul u * Additive.toMul v) : ℚˣ) : ℚ)) =
          padicValRat 3 ((Units.map zInv3ToRat.toMonoidHom (Additive.toMul u) : ℚˣ) : ℚ) +
            padicValRat 3 ((Units.map zInv3ToRat.toMonoidHom (Additive.toMul v) : ℚˣ) : ℚ) := by
          rw [map_mul, Units.val_mul]
          exact padicValRat.mul (Units.map zInv3ToRat.toMonoidHom (Additive.toMul u)).ne_zero
            (Units.map zInv3ToRat.toMonoidHom (Additive.toMul v)).ne_zero
        change ((padicValRat 3
            (((Units.map zInv3ToRat.toMonoidHom (Additive.toMul u * Additive.toMul v) : ℚˣ) :
              ℚ)) : ℤ) : k) = _
        rw [hm, Int.cast_add] }
  have hv3_three : v3 (Additive.ofMul zInv3ThreeUnit) = 1 := by
    have h3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide)
    change ((padicValRat 3
      ((Units.map zInv3ToRat.toMonoidHom zInv3ThreeUnit : ℚˣ) : ℚ) : ℤ) : k) = 1
    rw [map_zInv3ThreeUnit, h3, Int.cast_one]
  let cT (i : Fin 2) : groupCohomology.cocycles₁ (Rep.trivial k T k) :=
    ⟨fun u ↦ v3 (Additive.ofMul (u i)), by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro u v
      rw [Rep.trivial_ρ_apply]
      change v3 (Additive.ofMul (u i * v i)) = v3 (Additive.ofMul (v i)) + v3 (Additive.ofMul (u i))
      rw [ofMul_mul, map_add, add_comm]⟩
  let cGL : groupCohomology.cocycles₁ (Rep.trivial k G k) :=
    ⟨fun g ↦ v3 (Additive.ofMul (GeneralLinearGroup.det g)), by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g h
      rw [Rep.trivial_ρ_apply]
      change v3 (Additive.ofMul (GeneralLinearGroup.det (g * h))) = _
      rw [map_mul, ofMul_mul, map_add, add_comm]⟩
  let πT := groupCohomology.H1π (Rep.trivial k T k)
  let πG := groupCohomology.H1π (Rep.trivial k G k)
  have hswap : (groupCohomology.map (torusWeylHom R 2 (Equiv.swap 0 1))
      (A := Rep.trivial k T k) (B := Rep.trivial k T k)
      (𝟙 (Rep.trivial k T k)) 1).hom (πT.hom (cT 0)) = πT.hom (cT 1) := by
    refine (ConcreteCategory.congr_hom
      (groupCohomology.H1π_comp_map (torusWeylHom R 2 (Equiv.swap 0 1))
        (A := Rep.trivial k T k) (B := Rep.trivial k T k)
        (𝟙 (Rep.trivial k T k))) (cT 0)).trans ?_
    change πT.hom ((groupCohomology.mapCocycles₁ (torusWeylHom R 2 (Equiv.swap 0 1))
      (A := Rep.trivial k T k) (B := Rep.trivial k T k)
      (𝟙 (Rep.trivial k T k))).hom (cT 0)) = πT.hom (cT 1)
    congr 1
  have hne : πT.hom (cT 0) ≠ πT.hom (cT 1) := by
    intro heq
    have h0 := groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply (cT 0)
      (Additive.ofMul ![zInv3ThreeUnit, 1])
    have h1 := groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply (cT 1)
      (Additive.ofMul ![zInv3ThreeUnit, 1])
    have hc := congrArg (fun z ↦ (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k T k)).hom z
      (Additive.ofMul ![zInv3ThreeUnit, 1])) heq
    have heval : (cT 0) ![zInv3ThreeUnit, 1] = (cT 1) ![zInv3ThreeUnit, 1] :=
      h0.symm.trans (hc.trans h1)
    change v3 (Additive.ofMul zInv3ThreeUnit) = v3 0 at heval
    rw [hv3_three, map_zero] at heval
    exact one_ne_zero heval
  have hnot_weyl : πT.hom (cT 0) ∉ weylInvariantGroupCohomology k R k 2 1 := by
    rw [mem_weylInvariantGroupCohomology_iff]
    intro hw
    exact hne (hswap.symm.trans (hw (Equiv.swap 0 1))).symm
  refine ⟨πT.hom (cT 0), πT.hom (cT 1), hswap, hne, hnot_weyl, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact hnot_weyl (hc ▸ mem_weylInvariantGroupCohomology_of_res k R k 2 1 c)
  · intro hsum0
    rw [← map_add πT.hom] at hsum0
    have h0 := groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply (cT 0 + cT 1)
      (Additive.ofMul ![zInv3ThreeUnit, 1])
    have hc := congrArg (fun z ↦ (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k T k)).hom z
      (Additive.ofMul ![zInv3ThreeUnit, 1])) hsum0
    rw [map_zero] at hc
    have heval : (cT 0 + cT 1) ![zInv3ThreeUnit, 1] = 0 := h0.symm.trans hc
    change v3 (Additive.ofMul zInv3ThreeUnit) + v3 0 = 0 at heval
    rw [hv3_three, map_zero, add_zero] at heval
    exact one_ne_zero heval
  · refine ⟨πG.hom cGL, ?_⟩
    refine (ConcreteCategory.congr_hom
      (groupCohomology.H1π_comp_map (diagonalTorusHom R 2)
        (A := Rep.trivial k G k) (B := Rep.trivial k T k)
        (𝟙 (Rep.trivial k T k))) cGL).trans ?_
    change πT.hom ((groupCohomology.mapCocycles₁ (diagonalTorusHom R 2)
      (A := Rep.trivial k G k) (B := Rep.trivial k T k)
      (𝟙 (Rep.trivial k T k))).hom cGL) = πT.hom (cT 0) + πT.hom (cT 1)
    rw [← map_add πT.hom]
    congr 1
    ext u
    change v3 (Additive.ofMul (GeneralLinearGroup.det (diagonalTorusHom R 2 u))) =
      v3 (Additive.ofMul (u 0)) + v3 (Additive.ofMul (u 1))
    rw [det_diagonalTorusHom, Fin.prod_univ_two, ofMul_mul, map_add]

/-- **Singular Classifying-Space Sharpness on $B\mathrm{GL}_2(\mathbb{Z}[1/3])$**: for any
characteristic-zero coefficient ring $k$, there exist $c_0, c_1 \in
H^1(BT_2(\mathbb{Z}[1/3]); k)$ with $c_0 \notin H^1(BT_2; k)^{S_2}$, $c_0 \notin
\mathrm{im}((B\iota_2)^*)$, $c_0 + c_1 \neq 0$, and $c_0 + c_1 \in \mathrm{im}((B\iota_2)^*)$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
theorem gl2_zInv3_singularCohomology_sharpness (k : Type) [CommRing k] [CharZero k] :
    ∃ c₀ c₁ :
        (TopCat.of
          (TauCeti.classifyingSpace (Fin 2 → (Localization.Away (3 : ℤ))ˣ))).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) 1,
      c₀ ∉ weylInvariantSingularCohomology k (Localization.Away (3 : ℤ)) k 2 1 ∧
        c₀ ∉ Set.range (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k)
          (TopCat.ofHom (diagonalTorusClassifyingMap (Localization.Away (3 : ℤ)) 2)) 1).hom ∧
        c₀ + c₁ ≠ 0 ∧
        c₀ + c₁ ∈ Set.range (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k)
          (TopCat.ofHom (diagonalTorusClassifyingMap (Localization.Away (3 : ℤ)) 2)) 1).hom := by
  let R := Localization.Away (3 : ℤ)
  let isoT := torusClassifyingCohomologyIso k R k 2 1
  let isoG := glClassifyingCohomologyIso k R k 2 1
  obtain ⟨ξ₀, ξ₁, hs, hne, _, hnot_grp, hsum_ne, ⟨gClass, hgClass⟩⟩ :=
    gl2_zInv3_groupCohomology_sharpness k
  have hnat := glClassifyingCohomologyIso_diagonalTorus_naturality k R k 2 1
  have hnot_res : isoT.inv.hom ξ₀ ∉ Set.range
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (TopCat.ofHom (diagonalTorusClassifyingMap R 2)) 1).hom := by
    rintro ⟨bClass, hb⟩
    apply hnot_grp
    refine ⟨isoG.hom.hom bClass, ?_⟩
    have hcomm := ConcreteCategory.congr_hom hnat bClass
    have hleft : isoT.hom.hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (diagonalTorusClassifyingMap R 2)) 1).hom bClass) = ξ₀ :=
      (congrArg isoT.hom.hom hb).trans (ConcreteCategory.congr_hom isoT.inv_hom_id ξ₀)
    exact hcomm.symm.trans hleft
  have hnot_weyl : isoT.inv.hom ξ₀ ∉ weylInvariantSingularCohomology k R k 2 1 := by
    rw [mem_weylInvariantSingularCohomology_iff]
    intro hw
    have hw0 := hw (Equiv.swap 0 1)
    have hnatW := (torusWeylHom R 2
      (Equiv.swap 0 1)).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality k k 1
    have hcommW := ConcreteCategory.congr_hom hnatW (isoT.inv.hom ξ₀)
    have hid0 : isoT.hom.hom (isoT.inv.hom ξ₀) = ξ₀ :=
      ConcreteCategory.congr_hom isoT.inv_hom_id ξ₀
    have hleft : isoT.hom.hom ((TopCat.singularCohomologyMap
        (TopCat.ofHom (torusWeylHom R 2 (Equiv.swap 0 1)).classifyingSpaceMap) 1).hom
        (isoT.inv.hom ξ₀)) = ξ₀ :=
      (congrArg isoT.hom.hom hw0).trans hid0
    have hright : (groupCohomology.map (torusWeylHom R 2 (Equiv.swap 0 1))
        (A := Rep.trivial k (Fin 2 → Rˣ) k) (B := Rep.trivial k (Fin 2 → Rˣ) k)
        (𝟙 (Rep.trivial k (Fin 2 → Rˣ) k)) 1).hom (isoT.hom.hom (isoT.inv.hom ξ₀)) = ξ₁ :=
      (congrArg _ hid0).trans hs
    exact hne (hleft.symm.trans (hcommW.trans hright))
  refine ⟨isoT.inv.hom ξ₀, isoT.inv.hom ξ₁, hnot_weyl, hnot_res, ?_, ?_⟩
  · intro h0
    rw [← map_add isoT.inv.hom] at h0
    apply hsum_ne
    have h1 := congrArg isoT.hom.hom h0
    rw [map_zero] at h1
    exact (ConcreteCategory.congr_hom isoT.inv_hom_id (ξ₀ + ξ₁)).symm.trans h1
  · refine ⟨isoG.inv.hom gClass, ?_⟩
    have hcomm := ConcreteCategory.congr_hom hnat (isoG.inv.hom gClass)
    have hidG : isoG.hom.hom (isoG.inv.hom gClass) = gClass :=
      ConcreteCategory.congr_hom isoG.inv_hom_id gClass
    have hrhs : (groupCohomology.map (diagonalTorusHom R 2)
        (A := Rep.trivial k (GL (Fin 2) R) k) (B := Rep.trivial k (Fin 2 → Rˣ) k)
        (𝟙 (Rep.trivial k (Fin 2 → Rˣ) k)) 1).hom (isoG.hom.hom (isoG.inv.hom gClass)) =
        ξ₀ + ξ₁ :=
      (congrArg _ hidG).trans hgClass
    have h1 : isoT.inv.hom (isoT.hom.hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom (diagonalTorusClassifyingMap R 2)) 1).hom
          (isoG.inv.hom gClass))) =
        isoT.inv.hom (ξ₀ + ξ₁) :=
      congrArg isoT.inv.hom (hcomm.trans hrhs)
    have hidT : isoT.inv.hom (isoT.hom.hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom (diagonalTorusClassifyingMap R 2)) 1).hom
          (isoG.inv.hom gClass))) =
        (TopCat.singularCohomologyMap (TopCat.ofHom (diagonalTorusClassifyingMap R 2)) 1).hom
          (isoG.inv.hom gClass) :=
      ConcreteCategory.congr_hom isoT.hom_inv_id _
    exact hidT.symm.trans (h1.trans (map_add isoT.inv.hom ξ₀ ξ₁))

/-- **Concrete Witness 1 on $\mathrm{GL}_3(\mathbb{Q})$**: split representation $(3, 9, 81)$ has
$3$-adic Chern classes $(c_1, c_2, c_3, c_4) = (7, 14, 8, 0)$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
private theorem gl3_rat_threeAdic_chern_witness :
    ∃ u : Fin 3 → (Multiplicative ℤ →* ℚˣ),
      torusUniversalChernClass (ratPadicKummerHom 3 (by decide)) 1 u = 7 ∧
        torusUniversalChernClass (ratPadicKummerHom 3 (by decide)) 2 u = 14 ∧
        torusUniversalChernClass (ratPadicKummerHom 3 (by decide)) 3 u = 8 ∧
        torusUniversalChernClass (ratPadicKummerHom 3 (by decide)) 4 u = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let u3 : ℚˣ := Units.mk0 3 (by norm_num)
  let u : Fin 3 → (Multiplicative ℤ →* ℚˣ) :=
    ![zpowChar (u3 ^ 1), zpowChar (u3 ^ 2), zpowChar (u3 ^ 4)]
  have hv3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide)
  have hr0 : ratPadicKummerHom 3 (by decide) (u 0) = 1 := by
    rw [show u 0 = zpowChar (u3 ^ 1) from rfl, ratPadicKummerHom_zpowChar]
    simp [u3, hv3]
  have hr1 : ratPadicKummerHom 3 (by decide) (u 1) = 2 := by
    rw [show u 1 = zpowChar (u3 ^ 2) from rfl, ratPadicKummerHom_zpowChar]
    simp [u3, padicValRat.pow, hv3]
  have hr2 : ratPadicKummerHom 3 (by decide) (u 2) = 4 := by
    rw [show u 2 = zpowChar (u3 ^ 4) from rfl, ratPadicKummerHom_zpowChar]
    simp [u3, padicValRat.pow, hv3]
  have hpoly : torusUniversalTotalChernPoly (ratPadicKummerHom 3 (by decide)) u =
      1 + C 7 * X + C 14 * X ^ 2 + C 8 * X ^ 3 := by
    change AlgebraicTopology.totalChernPoly _ = _
    rw [AlgebraicTopology.totalChernPoly_def, Fin.prod_univ_three, hr0, hr1, hr2]
    simp only [map_one, map_ofNat]
    ring
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · rw [torusUniversalChernClass_one, Fin.sum_univ_three, hr0, hr1, hr2]
    norm_num
  · change (torusUniversalTotalChernPoly (ratPadicKummerHom 3 (by decide)) u).coeff 2 = 14
    rw [hpoly]
    simp [coeff_one, coeff_X]
  · rw [torusUniversalChernClass_top, Fin.prod_univ_three, hr0, hr1, hr2]
    norm_num
  · exact torusUniversalChernClass_eq_zero_of_lt (ratPadicKummerHom 3 (by decide)) (by decide) u

/-- **Concrete Witness 2 on $\mathrm{GL}_3(\mathbb{Q})$**: $2$-adic split representation
$(2, 8, 32)$ has Chern classes $(9, 23, 15)$, and its non-diagonal perturbation by $E_{02}(5)$
has $(0,2)$-entry $10$, global $c_1 = 9$, and stable first Chern class $9$
(`\label{prop:sc_simp_arithmetic_witnesses}`). -/
private theorem gl3_rat_twoAdic_nondiag_witness :
    ∃ (u : Fin 3 → (Multiplicative ℤ →* ℚˣ)) (M : GL (Fin 3) ℚ),
      torusUniversalChernClass (ratPadicKummerHom 2 (by decide)) 1 u = 9 ∧
        torusUniversalChernClass (ratPadicKummerHom 2 (by decide)) 2 u = 23 ∧
        torusUniversalChernClass (ratPadicKummerHom 2 (by decide)) 3 u = 15 ∧
        (M : Matrix (Fin 3) (Fin 3) ℚ) 0 2 = 10 ∧
        globalFirstChernClass (ratPadicKummerHom 2 (by decide)) (zpowChar M) = 9 ∧
        stableFirstChernClass (ratPadicKummerHom 2 (by decide))
          ((TauCeti.StableGeneralLinearGroup.of ℚ 3).comp (zpowChar M)) = 9 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  let u : Fin 3 → (Multiplicative ℤ →* ℚˣ) :=
    ![zpowChar (u2 ^ 1), zpowChar (u2 ^ 3), zpowChar (u2 ^ 5)]
  let D := diagonalTorusHom ℚ 3 ![u2 ^ 1, u2 ^ 3, u2 ^ 5]
  let E := TauCeti.transvectionUnit (A := ℚ) h02 5
  have hv2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
  have hr0 : ratPadicKummerHom 2 (by decide) (u 0) = 1 := by
    rw [show u 0 = zpowChar (u2 ^ 1) from rfl, ratPadicKummerHom_zpowChar]
    simp [u2, hv2]
  have hr1 : ratPadicKummerHom 2 (by decide) (u 1) = 3 := by
    rw [show u 1 = zpowChar (u2 ^ 3) from rfl, ratPadicKummerHom_zpowChar]
    simp [u2, padicValRat.pow, hv2]
  have hr2 : ratPadicKummerHom 2 (by decide) (u 2) = 5 := by
    rw [show u 2 = zpowChar (u2 ^ 5) from rfl, ratPadicKummerHom_zpowChar]
    simp [u2, padicValRat.pow, hv2]
  have hpoly : torusUniversalTotalChernPoly (ratPadicKummerHom 2 (by decide)) u =
      1 + C 9 * X + C 23 * X ^ 2 + C 15 * X ^ 3 := by
    change AlgebraicTopology.totalChernPoly _ = _
    rw [AlgebraicTopology.totalChernPoly_def, Fin.prod_univ_three, hr0, hr1, hr2]
    simp only [map_one, map_ofNat]
    ring
  have hdet : GeneralLinearGroup.det (D * E) = u2 ^ 9 := by
    rw [map_mul, TauCeti.det_transvectionUnit, mul_one, det_diagonalTorusHom, Fin.prod_univ_three]
    have h0 : ![u2 ^ 1, u2 ^ 3, u2 ^ 5] 0 = u2 ^ 1 := rfl
    have h1 : ![u2 ^ 1, u2 ^ 3, u2 ^ 5] 1 = u2 ^ 3 := rfl
    have h2 : ![u2 ^ 1, u2 ^ 3, u2 ^ 5] 2 = u2 ^ 5 := rfl
    rw [h0, h1, h2]
    group
  refine ⟨u, D * E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [torusUniversalChernClass_one, Fin.sum_univ_three, hr0, hr1, hr2]
    norm_num
  · change (torusUniversalTotalChernPoly (ratPadicKummerHom 2 (by decide)) u).coeff 2 = 23
    rw [hpoly]
    simp [coeff_one, coeff_X]
  · rw [torusUniversalChernClass_top, Fin.prod_univ_three, hr0, hr1, hr2]
    norm_num
  · simp [D, E, u2, TauCeti.coe_transvectionUnit, Matrix.diagonal_mul, Matrix.transvection, h02]
    norm_num
  · change ratPadicKummerHom 2 (by decide) (GeneralLinearGroup.det.comp (zpowChar (D * E))) = 9
    rw [comp_zpowChar, hdet, ratPadicKummerHom_zpowChar]
    simp [u2, padicValRat.pow, hv2]
  · rw [stableFirstChernClass_of]
    change ratPadicKummerHom 2 (by decide) (GeneralLinearGroup.det.comp (zpowChar (D * E))) = 9
    rw [comp_zpowChar, hdet, ratPadicKummerHom_zpowChar]
    simp [u2, padicValRat.pow, hv2]

end PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial

end
