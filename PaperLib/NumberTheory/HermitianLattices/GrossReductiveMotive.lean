module

public import PaperLib.NumberTheory.HermitianLattices.WeylInvariantDegrees
public import PaperLib.NumberTheory.HermitianLattices.LinearGroupCount
public import PaperLib.NumberTheory.HermitianLattices.FiniteUnitaryCount
public import PaperLib.NumberTheory.HermitianLattices.SymplecticPointCount
public import PaperLib.NumberTheory.HermitianLattices.BraunRamifiedDensity

@[expose] public section

/-!
# The Gross Motive of a Reductive Group, Steinberg Point Counts, and Artin--Hecke Euler Products

This headline module unifies the Chevalley--Solomon invariant-degree combinatorics of
`WeylInvariantDegrees`, the finite-field point-count theories of `LinearGroupCount`,
`FiniteUnitaryCount`, and `SymplecticPointCount`, and the local and $S$-arithmetic Euler density
theory of `BraunRamifiedDensity` into a self-contained account of B. H. Gross's Artin--Tate motive
of a connected reductive group (*Invent. Math.* **130**, 1997, 287--313) and R. Steinberg's
Frobenius point-count formula (*Mem. Amer. Math. Soc.* **80**, 1968).

## Main results

1. **Direct-sum calculus and exact-sequence splittings of `GrossCharacterMotive`**
   (`\label{def:hl-grm-direct-sum-degrees}`, `\label{thm:hl-grm-direct-sum-calculus}`,
   `\label{thm:hl-grm-exact-sequence-splittings}`):
   `GrossCharacterMotive.directSum` and `GrossCharacterMotive.degreeList` satisfy additivity of
   `reductiveDimFromDegrees`, `rootCountFromDegrees`, `compactSphereDimSum`, and
   `archimedeanPiExponent`, multiplicativity of `weylOrderFromDegrees`, `poincarePoly`,
   `chevalleyTorusFactorPoly`, `localMotiveDensity`, `localMotiveEulerFactor`, and
   `motiveBernoulliProduct`, and exact conjunction compatibility for `SatisfiesGrossCompactParity`.
   This gives the determinant splitting $M_{\mathrm{GL}_n} = \mathbb{Q}(0) \oplus M_{\mathrm{SL}_n}$
   ($n \ge 1$) and the Pfaffian splitting
   $M_{\mathrm{SO}_{2n}} = M_{\mathrm{Sp}_{2(n-1)}} \oplus \mathbb{Q}(1 - n)$.
2. **Steinberg--Gross point-count theorem over finite fields**
   (`\label{lem:hl-grm-split-classical-densities}`, `\label{thm:hl-grm-master-split-point-count}`,
   `\label{cor:hl-grm-sp2-sl2-coincidence}`, `\label{thm:hl-grm-unitary-split-inert-dichotomy}`):
   over any finite field $F$, the normalized finite-group point count $|G(F)| / |F|^{\dim G}$
   equals `localMotiveDensity M (Fintype.card F) = (localMotiveEulerFactor M (Fintype.card F))⁻¹`
   across $\mathrm{GL}_n(F)$, $\mathrm{SL}_n(F)$, $\mathrm{PGL}_n(F)$, $\mathrm{Sp}_{2n}(F)$ (both
   block and flat models, with $\mathrm{Sp}_2(F) \simeq^* \mathrm{SL}_2(F)$ matching $[2]$), and
   outer-form unitary groups $\mathrm{U}_n(E/\mathbb{F}_q)$ in arbitrary characteristic, culminating
   in the unramified split/inert prime dichotomy for `unitaryGrossMotive χE n` at $p \nmid D$.
3. **Global $S$-arithmetic Artin--Hecke $L$-products and ramified-vs-unramified comparison**
   (`\label{thm:hl-grm-artin-hecke-bridge}`, `\label{thm:hl-grm-s-arithmetic-ramified}`):
   identifies `localMotiveDensity (unitaryGrossMotive χE n)` with `unramifiedUnitaryDensity`,
   establishes the Ennola inert-to-split odd-index ratio formula and strict inequality $> 1$,
   proves $S$-arithmetic disjoint-union multiplicativity, reciprocity, and bounds, identifies the
   ramified primitive Euler density with the half-rank symplectic motive density
   `localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p`, and contrasts the
   inert Hensel lift on `RamifiedQuadRing` against Prasad--Braun ramified modification factors.
4. **Gross's Theorem 4.1 compact-inner-form classification and consolidated sharpness suite**
   (`\label{thm:hl-grm-compact-parity-classification}`,
   `\label{thm:hl-grm-hypothesis-sharpness-suite}`,
   `\label{cor:hl-grm-concrete-finite-field-witnesses}`):
   proves necessary-and-sufficient (`↔`) parity criteria across all classical, exceptional, and
   quadratic unitary families, evaluates $\mathrm{SO}_4$ and $G_2$ Bernoulli products, and
   consolidates the sharpness counterexamples over $\mathbb{Z}/4\mathbb{Z}$, trivial involution on
   $\mathbb{F}_3$, odd-dimensional alternating vs characteristic-$2$ skew forms, and non-tempered
   spectral weights alongside concrete evaluations on $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_4,
   \mathbb{F}_9$, and `GaloisField p (2 * k)`.
-/

namespace NumberTheory.HermitianLattices

private lemma motive_ext_summands {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    {M₁ M₂ : GrossCharacterMotive R N} (h : M₁.summands = M₂.summands) : M₁ = M₂ := by
  cases M₁
  cases M₂
  cases h
  rfl

private lemma summands_mapRingHom_eq {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (M : GrossCharacterMotive R N) :
    (M.mapRingHom f).summands =
      M.summands.map fun s ↦ (s.1, (s.2.ringHomComp f : DirichletCharacter S N)) := rfl

private lemma glInvariantDegrees_eq (n : ℕ) : glInvariantDegrees n = List.range' 1 n := rfl

private lemma slInvariantDegrees_eq (n : ℕ) : slInvariantDegrees n = List.range' 2 (n - 1) := rfl

private lemma spInvariantDegrees_eq (n : ℕ) :
    spInvariantDegrees n = (List.range' 1 n).map (2 * ·) := rfl

private lemma localMotiveDensity_eq_prod {D : ℕ} (M : GrossRatMotive D) (q : ℕ) :
    localMotiveDensity M q =
      (M.summands.map fun s ↦ 1 - s.2 (q : ZMod D) * (q : ℚ) ^ (-(s.1 : ℤ))).prod := rfl

private lemma grossGLDensity_eq (n : ℕ) (q : ℚ) :
    grossGLDensity n q = ∏ j ∈ Finset.Icc 1 n, (1 - q ^ (-(j : ℤ))) := rfl

private lemma grossUnitaryLocalDensity_eq (n : ℕ) (q eps : ℚ) :
    grossUnitaryLocalDensity n q eps =
      ∏ j ∈ Finset.Icc 1 n, (1 - eps ^ j * q ^ (-(j : ℤ))) := rfl

private lemma unramifiedUnitaryDensity_eq {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    unramifiedUnitaryDensity χE n p =
      ∏ j ∈ Finset.Icc 1 n, (1 - (χE (p : ZMod D)) ^ j * (p : ℚ) ^ (-(j : ℤ))) := rfl

private lemma localArtinHeckeLProduct_eq {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    localArtinHeckeLProduct χE n p = (unramifiedUnitaryDensity χE n p)⁻¹ := rfl

/-! ### 1. Direct-Sum Calculus and Exact-Sequence Decompositions of Character Motives -/

namespace GrossCharacterMotive

/-- Zero character motive with empty summand list (\label{def:hl-grm-direct-sum-degrees}). -/
def zero (R : Type*) [CommMonoidWithZero R] (N : ℕ) : GrossCharacterMotive R N := ⟨[]⟩

/-- Single-summand character motive `χ(1 - d)` at invariant degree `d`
(\label{def:hl-grm-direct-sum-degrees}). -/
def singleton {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (d : ℕ) (χ : DirichletCharacter R N) : GrossCharacterMotive R N := ⟨[(d, χ)]⟩

/-- Direct sum $M_1 \oplus M_2$ of character motives of modulus `N`, concatenating summands
(\label{def:hl-grm-direct-sum-degrees}). -/
def directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) : GrossCharacterMotive R N :=
  ⟨M₁.summands ++ M₂.summands⟩

/-- Underlying list of invariant degrees $(d_1, \dots, d_r)$ of a character motive
(\label{def:hl-grm-direct-sum-degrees}). -/
def degreeList {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M : GrossCharacterMotive R N) : List ℕ := M.summands.map Prod.fst

/-- Summand list of `GrossCharacterMotive.zero` is empty (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem summands_zero (R : Type*) [CommMonoidWithZero R] (N : ℕ) :
    (zero R N).summands = [] := rfl

/-- Summand list of `M₁.directSum M₂` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem summands_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    (M₁.directSum M₂).summands = M₁.summands ++ M₂.summands := rfl

/-- Degree list of `GrossCharacterMotive.zero` is empty (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem degreeList_zero (R : Type*) [CommMonoidWithZero R] (N : ℕ) :
    (zero R N).degreeList = [] := rfl

/-- Concatenation law for `degreeList` on direct sums (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem degreeList_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    (M₁.directSum M₂).degreeList = M₁.degreeList ++ M₂.degreeList := by
  simp [degreeList, List.map_append]

/-- Scalar extension preserves `degreeList` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem degreeList_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (M : GrossCharacterMotive R N) :
    (M.mapRingHom f).degreeList = M.degreeList := by
  simp [degreeList, summands_mapRingHom_eq, List.map_map]

/-- Complex scalar extension preserves `degreeList` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem degreeList_toComplex {N : ℕ} (M : GrossRatMotive N) :
    M.toComplex.degreeList = M.degreeList :=
  M.degreeList_mapRingHom (algebraMap ℚ ℂ)

/-- Length of `degreeList` equals summand count (\label{def:hl-grm-direct-sum-degrees}). -/
@[scoped simp] theorem length_degreeList {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M : GrossCharacterMotive R N) : M.degreeList.length = M.summands.length := by
  simp [degreeList]

/-- Left unit law for `directSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem zero_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M : GrossCharacterMotive R N) : (zero R N).directSum M = M := by
  cases M
  rfl

/-- Right unit law for `directSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem directSum_zero {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M : GrossCharacterMotive R N) : M.directSum (zero R N) = M := by
  cases M
  simp [directSum, zero]

/-- Associativity of `directSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem directSum_assoc {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ M₃ : GrossCharacterMotive R N) :
    (M₁.directSum M₂).directSum M₃ = M₁.directSum (M₂.directSum M₃) := by
  simp [directSum, List.append_assoc]

/-- Scalar extension commutes with `directSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem mapRingHom_directSum {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (M₁ M₂ : GrossCharacterMotive R N) :
    (M₁.directSum M₂).mapRingHom f = (M₁.mapRingHom f).directSum (M₂.mapRingHom f) := by
  apply motive_ext_summands
  simp [summands_mapRingHom_eq, List.map_append]

/-- Complex scalar extension commutes with `directSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem toComplex_directSum {N : ℕ} (M₁ M₂ : GrossRatMotive N) :
    (M₁.directSum M₂).toComplex = M₁.toComplex.directSum M₂.toComplex :=
  M₁.mapRingHom_directSum (algebraMap ℚ ℂ) M₂

end GrossCharacterMotive

open scoped GrossCharacterMotive

/-- Gross Artin--Tate motive $\mathbb{Q}(0)$ of the split multiplicative group $\mathbb{G}_m$
(\label{def:hl-grm-direct-sum-degrees}). -/
noncomputable def grossMotiveGm : GrossRatMotive 1 := splitReductiveMotive [1]

/-- Pfaffian Tate summand $\mathbb{Q}(1 - n)$ in $M_{\mathrm{SO}_{2n}}$
(\label{def:hl-grm-direct-sum-degrees}). -/
noncomputable def grossMotivePfaffian (n : ℕ) : GrossRatMotive 1 := splitReductiveMotive [n]

/-- Degree list of `splitReductiveMotive ds` is `ds` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem grossMotive_degreeList_splitReductiveMotive (ds : List ℕ) :
    (splitReductiveMotive ds).degreeList = ds := by
  simp [GrossCharacterMotive.degreeList, summands_splitReductiveMotive, List.map_map,
    Function.comp_def]

/-- Degree list of `unitaryGrossMotive χE n` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem grossMotive_degreeList_unitaryGrossMotive {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    (unitaryGrossMotive χE n).degreeList = glInvariantDegrees n := by
  simp [GrossCharacterMotive.degreeList, summands_unitaryGrossMotive, glInvariantDegrees_eq,
    List.map_map, Function.comp_def]

/-- Degree list of `grossMotiveGm` is `[1]` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem grossMotive_degreeList_Gm : grossMotiveGm.degreeList = [1] :=
  grossMotive_degreeList_splitReductiveMotive [1]

/-- Degree list of `grossMotivePfaffian n` is `[n]` (\label{def:hl-grm-direct-sum-degrees}). -/
@[simp] theorem grossMotive_degreeList_pfaffian (n : ℕ) :
    (grossMotivePfaffian n).degreeList = [n] := grossMotive_degreeList_splitReductiveMotive [n]

/-- Concatenation of degree lists corresponds to direct sum of split reductive motives
(\label{def:hl-grm-direct-sum-degrees}). -/
theorem grossMotive_splitReductiveMotive_append (ds₁ ds₂ : List ℕ) :
    splitReductiveMotive (ds₁ ++ ds₂) =
      (splitReductiveMotive ds₁).directSum (splitReductiveMotive ds₂) := by
  apply motive_ext_summands
  simp [summands_splitReductiveMotive, List.map_append]

/-- Additivity of `reductiveDimFromDegrees` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_reductiveDim_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    reductiveDimFromDegrees (M₁.directSum M₂).degreeList =
      reductiveDimFromDegrees M₁.degreeList + reductiveDimFromDegrees M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, reductiveDimFromDegrees_append]

/-- Additivity of `rootCountFromDegrees` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_rootCount_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    rootCountFromDegrees (M₁.directSum M₂).degreeList =
      rootCountFromDegrees M₁.degreeList + rootCountFromDegrees M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, rootCountFromDegrees_append]

/-- Additivity of `compactSphereDimSum` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_compactSphereDimSum_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    compactSphereDimSum (M₁.directSum M₂).degreeList =
      compactSphereDimSum M₁.degreeList + compactSphereDimSum M₂.degreeList := by simp

/-- Additivity of `archimedeanPiExponent` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_archimedeanPiExponent_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    archimedeanPiExponent (M₁.directSum M₂).degreeList =
      archimedeanPiExponent M₁.degreeList + archimedeanPiExponent M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, archimedeanPiExponent_append]

/-- Multiplicativity of `weylOrderFromDegrees` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_weylOrder_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    weylOrderFromDegrees (M₁.directSum M₂).degreeList =
      weylOrderFromDegrees M₁.degreeList * weylOrderFromDegrees M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, weylOrderFromDegrees_append]

/-- Multiplicativity of `poincarePoly` on append (\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem grossMotive_poincarePoly_append (ds₁ ds₂ : List ℕ) :
    poincarePoly (ds₁ ++ ds₂) = poincarePoly ds₁ * poincarePoly ds₂ := by
  induction ds₁ with
  | nil => simp
  | cons d ds ih => rw [List.cons_append, poincarePoly_cons, poincarePoly_cons, ih, mul_assoc]

/-- Multiplicativity of `poincarePoly` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_poincarePoly_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    poincarePoly (M₁.directSum M₂).degreeList =
      poincarePoly M₁.degreeList * poincarePoly M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, grossMotive_poincarePoly_append]

/-- Multiplicativity of `chevalleyTorusFactorPoly` under list concatenation
(\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem grossMotive_chevalleyTorusFactorPoly_append (ds₁ ds₂ : List ℕ) :
    chevalleyTorusFactorPoly (ds₁ ++ ds₂) =
      chevalleyTorusFactorPoly ds₁ * chevalleyTorusFactorPoly ds₂ := by
  induction ds₁ with
  | nil => simp
  | cons d ds ih =>
    rw [List.cons_append, chevalleyTorusFactorPoly_cons, chevalleyTorusFactorPoly_cons, ih,
      mul_assoc]

/-- Multiplicativity of `chevalleyTorusFactorPoly` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_chevalleyTorusFactorPoly_directSum {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    (M₁ M₂ : GrossCharacterMotive R N) :
    chevalleyTorusFactorPoly (M₁.directSum M₂).degreeList =
      chevalleyTorusFactorPoly M₁.degreeList * chevalleyTorusFactorPoly M₂.degreeList := by
  rw [GrossCharacterMotive.degreeList_directSum, grossMotive_chevalleyTorusFactorPoly_append]

/-- Local density of the zero motive equals $1$ (\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem grossMotive_localMotiveDensity_zero (D q : ℕ) :
    localMotiveDensity (GrossCharacterMotive.zero ℚ D) q = 1 := rfl

/-- Multiplicativity of `localMotiveDensity` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_localMotiveDensity_directSum {D : ℕ} (M₁ M₂ : GrossRatMotive D) (q : ℕ) :
    localMotiveDensity (M₁.directSum M₂) q =
      localMotiveDensity M₁ q * localMotiveDensity M₂ q := by
  simp [localMotiveDensity_eq_prod, List.map_append, List.prod_append]

/-- Local Euler factor of the zero motive equals $1$ (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_localMotiveEulerFactor_zero (D q : ℕ) :
    localMotiveEulerFactor (GrossCharacterMotive.zero ℚ D) q = 1 := by
  rw [localMotiveEulerFactor_def, grossMotive_localMotiveDensity_zero, inv_one]

/-- Multiplicativity of `localMotiveEulerFactor` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_localMotiveEulerFactor_directSum {D : ℕ} (M₁ M₂ : GrossRatMotive D) (q : ℕ) :
    localMotiveEulerFactor (M₁.directSum M₂) q =
      localMotiveEulerFactor M₁ q * localMotiveEulerFactor M₂ q := by
  rw [localMotiveEulerFactor_def, localMotiveEulerFactor_def, localMotiveEulerFactor_def,
    grossMotive_localMotiveDensity_directSum, mul_inv]

/-- Bernoulli product of the zero motive equals $1$ (\label{thm:hl-grm-direct-sum-calculus}). -/
@[simp] theorem grossMotive_motiveBernoulliProduct_zero (N : ℕ) [NeZero N] :
    motiveBernoulliProduct (GrossCharacterMotive.zero ℚ N) = 1 := rfl

/-- Multiplicativity of `motiveBernoulliProduct` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_motiveBernoulliProduct_directSum {N : ℕ} [NeZero N]
    (M₁ M₂ : GrossRatMotive N) :
    motiveBernoulliProduct (M₁.directSum M₂) =
      motiveBernoulliProduct M₁ * motiveBernoulliProduct M₂ := by
  simp [motiveBernoulliProduct_def, List.map_append, List.prod_append]

/-- Zero motive satisfies `SatisfiesGrossCompactParity` (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_compactParity_zero (N : ℕ) :
    SatisfiesGrossCompactParity (GrossCharacterMotive.zero ℚ N) :=
  fun _ hs ↦ False.elim (by cases hs)

/-- Direct sum $M_1 \oplus M_2$ satisfies Gross's compact-modulo-center parity criterion if and
only if both $M_1$ and $M_2$ satisfy it (\label{thm:hl-grm-direct-sum-calculus}). -/
theorem grossMotive_compactParity_directSum_iff {N : ℕ} (M₁ M₂ : GrossRatMotive N) :
    SatisfiesGrossCompactParity (M₁.directSum M₂) ↔
      SatisfiesGrossCompactParity M₁ ∧ SatisfiesGrossCompactParity M₂ := by
  constructor
  · intro h
    refine ⟨fun s hs hcond ↦ h s (List.mem_append_left _ hs) hcond,
      fun s hs hcond ↦ h s (List.mem_append_right _ hs) hcond⟩
  · rintro ⟨h₁, h₂⟩ s hs hcond
    rcases List.mem_append.mp hs with hs₁ | hs₂
    · exact h₁ s hs₁ hcond
    · exact h₂ s hs₂ hcond

private lemma one_dirichlet_modOne_eval (x : ZMod 1) :
    (1 : DirichletCharacter ℚ 1) x = 1 := by
  have hx : x = 1 := Subsingleton.elim x 1
  rw [hx, map_one]

/-- Unramified local Frobenius density of `grossMotiveGm` equals $1 - q^{-1}$
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_localDensity_Gm (q : ℕ) :
    localMotiveDensity grossMotiveGm q = 1 - (q : ℚ) ^ (-1 : ℤ) := by
  rw [grossMotiveGm, localMotiveDensity_eq_prod, summands_splitReductiveMotive]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [one_dirichlet_modOne_eval, one_mul]
  rfl

/-- Motivic Bernoulli product of `grossMotiveGm` equals $\zeta(0) = -1/2$
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_motiveBernoulliProduct_Gm :
    motiveBernoulliProduct grossMotiveGm = -1 / 2 :=
  motiveBernoulliProduct_glInvariantDegrees_one

/-- Unramified local Frobenius density of `grossMotivePfaffian n` equals $1 - q^{-n}$
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_localDensity_pfaffian (n q : ℕ) :
    localMotiveDensity (grossMotivePfaffian n) q = 1 - (q : ℚ) ^ (-(n : ℤ)) := by
  rw [grossMotivePfaffian, localMotiveDensity_eq_prod, summands_splitReductiveMotive]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [one_dirichlet_modOne_eval, one_mul]

/-- Exact-sequence motivic splitting $M_{\mathrm{GL}_n} = M_{\mathbb{G}_m} \oplus M_{\mathrm{SL}_n}$
for $n \ge 1$, corresponding to $1 \to \mathrm{SL}_n \to \mathrm{GL}_n \xrightarrow{\det}
\mathbb{G}_m \to 1$ (\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_gl_eq_gm_directSum_sl {n : ℕ} (hn : 1 ≤ n) :
    splitReductiveMotive (glInvariantDegrees n) =
      grossMotiveGm.directSum (splitReductiveMotive (slInvariantDegrees n)) := by
  have hdeg : glInvariantDegrees n = [1] ++ slInvariantDegrees n :=
    glInvariantDegrees_eq_cons_slInvariantDegrees hn
  rw [hdeg, grossMotive_splitReductiveMotive_append]
  rfl

/-- Multiplicative splitting of local densities, Euler factors, motivic Bernoulli products, and
Solomon--Poincaré polynomials for $\mathrm{GL}_n = \mathbb{G}_m \rtimes \mathrm{SL}_n$ ($n \ge 1$)
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_gl_splitting_invariants {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) q =
        (1 - (q : ℚ) ^ (-1 : ℤ)) *
          localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) q ∧
      localMotiveEulerFactor (splitReductiveMotive (glInvariantDegrees n)) q =
        localMotiveEulerFactor grossMotiveGm q *
          localMotiveEulerFactor (splitReductiveMotive (slInvariantDegrees n)) q ∧
      motiveBernoulliProduct (splitReductiveMotive (glInvariantDegrees n)) =
        (-1 / 2 : ℚ) * motiveBernoulliProduct (splitReductiveMotive (slInvariantDegrees n)) ∧
      poincarePoly (glInvariantDegrees n) = poincarePoly (slInvariantDegrees n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [grossMotive_gl_eq_gm_directSum_sl hn, grossMotive_localMotiveDensity_directSum,
      grossMotive_localDensity_Gm]
  · rw [grossMotive_gl_eq_gm_directSum_sl hn, grossMotive_localMotiveEulerFactor_directSum]
  · rw [grossMotive_gl_eq_gm_directSum_sl hn, grossMotive_motiveBernoulliProduct_directSum,
      grossMotive_motiveBernoulliProduct_Gm]
  · rw [glInvariantDegrees_eq_cons_slInvariantDegrees hn, poincarePoly_cons]
    simp

/-- Pfaffian motivic splitting $M_{\mathrm{SO}_{2n}} = M_{\mathrm{Sp}_{2(n-1)}} \oplus
\mathbb{Q}(1 - n)$ for $n \ge 1$ (\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_soEven_eq_sp_directSum_pfaffian {n : ℕ} (hn : 1 ≤ n) :
    splitReductiveMotive (soEvenInvariantDegrees n) =
      (splitReductiveMotive (spInvariantDegrees (n - 1))).directSum (grossMotivePfaffian n) := by
  rw [soEvenInvariantDegrees_eq_sp_append hn, grossMotive_splitReductiveMotive_append]
  rfl

/-- Multiplicative splitting of local densities, Euler factors, and motivic Bernoulli products
under the Pfaffian decomposition of $\mathrm{SO}_{2n}$ ($n \ge 1$)
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_soEven_pfaffian_splitting_invariants {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    localMotiveDensity (splitReductiveMotive (soEvenInvariantDegrees n)) q =
        localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n - 1))) q *
          (1 - (q : ℚ) ^ (-(n : ℤ))) ∧
      localMotiveEulerFactor (splitReductiveMotive (soEvenInvariantDegrees n)) q =
        localMotiveEulerFactor (splitReductiveMotive (spInvariantDegrees (n - 1))) q *
          localMotiveEulerFactor (grossMotivePfaffian n) q ∧
      motiveBernoulliProduct (splitReductiveMotive (soEvenInvariantDegrees n)) =
        motiveBernoulliProduct (splitReductiveMotive (spInvariantDegrees (n - 1))) *
          motiveBernoulliProduct (grossMotivePfaffian n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [grossMotive_soEven_eq_sp_directSum_pfaffian hn, grossMotive_localMotiveDensity_directSum,
      grossMotive_localDensity_pfaffian]
  · rw [grossMotive_soEven_eq_sp_directSum_pfaffian hn,
      grossMotive_localMotiveEulerFactor_directSum]
  · rw [grossMotive_soEven_eq_sp_directSum_pfaffian hn,
      grossMotive_motiveBernoulliProduct_directSum]

/-- Inductive rank-step decomposition of the outer unitary Gross motive:
$M_{\mathrm{U}(n+1)} = M_{\mathrm{U}(n)} \oplus \chi_E^{n+1}(-n)$
(\label{thm:hl-grm-exact-sequence-splittings}). -/
theorem grossMotive_unitary_succ_eq_directSum {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) :
    unitaryGrossMotive χE (n + 1) =
      (unitaryGrossMotive χE n).directSum ⟨[(n + 1, χE ^ (n + 1))]⟩ := by
  have hr : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
    rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
  apply motive_ext_summands
  simp [summands_unitaryGrossMotive, hr, List.map_append]

/-! ### 2. Master Steinberg--Gross Point-Count Theorem Across Classical Families -/

private lemma prod_map_range'_one {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range' 1 n).map f).prod = ∏ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hrc : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hrc, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih,
      hIcc, Finset.prod_insert hnotmem, mul_comm]

private lemma prod_map_range'_two {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (hn : 1 ≤ n) :
    ((List.range' 2 (n - 1)).map f).prod = ∏ j ∈ Finset.Icc 2 n, f j := by
  have aux : ∀ m : ℕ, ((List.range' 2 m).map f).prod = ∏ j ∈ Finset.Icc 2 (m + 1), f j := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hrc : List.range' 2 (k + 1) = List.range' 2 k ++ [k + 2] := by
        rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
      have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 2 ∉ Finset.Icc 2 (k + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hrc, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih,
        hIcc, Finset.prod_insert hnotmem, mul_comm]
  have hn1 : n - 1 + 1 = n := by omega
  simpa [hn1] using aux (n - 1)

/-- Double-inversion identity `(localMotiveEulerFactor M q)⁻¹ = localMotiveDensity M q` in `ℚ`
(\label{lem:hl-grm-split-classical-densities}). -/
theorem steinbergMotive_inv_localMotiveEulerFactor {D : ℕ} (M : GrossRatMotive D) (q : ℕ) :
    (localMotiveEulerFactor M q)⁻¹ = localMotiveDensity M q := by
  rw [localMotiveEulerFactor_def, inv_inv]

/-- Identification of `localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) q` with
`grossGLDensity n q` (\label{lem:hl-grm-split-classical-densities}). -/
theorem steinbergMotive_localDensity_gl_eq_grossGLDensity (n q : ℕ) :
    localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) q =
      grossGLDensity n (q : ℚ) := by
  rw [grossGLDensity_eq]
  exact localMotiveDensity_splitReductiveMotive_gl n q

/-- Explicit Frobenius density formula $\prod_{j=2}^n (1 - q^{-j}) = \delta_{\mathrm{SL}_n}(q)$
for `splitReductiveMotive (slInvariantDegrees n)` ($n \ge 1$)
(\label{lem:hl-grm-split-classical-densities}). -/
theorem steinbergMotive_localDensity_sl {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) q =
        ∏ j ∈ Finset.Icc 2 n, (1 - (q : ℚ) ^ (-(j : ℤ))) ∧
      localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) q =
        grossSLDensity n (q : ℚ) := by
  have hprod :
      localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) q =
        ∏ j ∈ Finset.Icc 2 n, (1 - (q : ℚ) ^ (-(j : ℤ))) := by
    rw [localMotiveDensity_eq_prod, summands_splitReductiveMotive, slInvariantDegrees_eq,
      List.map_map, ← prod_map_range'_two _ hn]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [one_dirichlet_modOne_eval, one_mul]
  exact ⟨hprod, hprod.trans rfl⟩

/-- Explicit Frobenius density formula $\prod_{j=1}^n (1 - q^{-2j})$ for
`splitReductiveMotive (spInvariantDegrees n)` (\label{lem:hl-grm-split-classical-densities}). -/
theorem steinbergMotive_localDensity_sp (n q : ℕ) :
    localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) q =
      ∏ j ∈ Finset.Icc 1 n, (1 - (q : ℚ) ^ (-(2 * (j : ℤ)))) := by
  rw [localMotiveDensity_eq_prod, summands_splitReductiveMotive, spInvariantDegrees_eq,
    List.map_map, List.map_map, ← prod_map_range'_one]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_dirichlet_modOne_eval, one_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- Equality of unramified local motive densities for the Langlands-dual root systems $B_n$
($\mathrm{SO}_{2n+1}$) and $C_n$ ($\mathrm{Sp}_{2n}$)
(\label{lem:hl-grm-split-classical-densities}). -/
@[simp]
theorem steinbergMotive_localDensity_soOdd_eq_sp (n q : ℕ) :
    localMotiveDensity (splitReductiveMotive (soOddInvariantDegrees n)) q =
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) q := rfl

/-- Strict positivity and Euler-factor inversion for any split reductive motive with positive
invariant degrees at $q \ge 2$ (\label{lem:hl-grm-split-classical-densities}). -/
theorem steinbergMotive_split_localDensity_pos {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d)
    {q : ℕ} (hq : 2 ≤ q) :
    0 < localMotiveDensity (splitReductiveMotive ds) q ∧
      localMotiveDensity (splitReductiveMotive ds) q *
        localMotiveEulerFactor (splitReductiveMotive ds) q = 1 := by
  have hpos : 0 < localMotiveDensity (splitReductiveMotive ds) q := by
    refine localMotiveDensity_pos (splitReductiveMotive ds) hq ?_ ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨d, hd, rfl⟩
      exact hds d hd
    · intro s hs _
      rcases List.mem_map.mp hs with ⟨d, _, rfl⟩
      dsimp only
      rw [one_dirichlet_modOne_eval]
      exact Or.inr (Or.inr rfl)
  exact ⟨hpos, mul_inv_cancel₀ (ne_of_gt hpos)⟩

/-- Steinberg--Gross point-count theorem for $\mathrm{GL}_n(F)$ over any finite field $F$, bridged
directly to `reductiveDimFromDegrees (glInvariantDegrees n)` and `splitReductiveMotive`
(\label{thm:hl-grm-master-split-point-count}). -/
theorem steinbergMotive_pointCount_generalLinearGroup (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
      localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) (Fintype.card F) ∧
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (glInvariantDegrees n)) (Fintype.card F))⁻¹ ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) = glSteinbergPoly n (Fintype.card F) := by
  have hdim : reductiveDimFromDegrees (glInvariantDegrees n) = n ^ 2 :=
    reductiveDimFromDegrees_glInvariantDegrees n
  have hdens :
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
          (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) (Fintype.card F) := by
    rw [hdim, gross_pointCount_density_generalLinearGroup]
    exact (localMotiveDensity_splitReductiveMotive_gl n (Fintype.card F)).symm
  exact ⟨hdens, hdens.trans (steinbergMotive_inv_localMotiveEulerFactor _ _).symm,
    card_generalLinearGroup_eq_glSteinbergPoly F n⟩

/-- Steinberg--Gross point-count theorem for the simply connected group $\mathrm{SL}_n(F)$ and
isogenous adjoint group $\mathrm{PGL}_n(F)$ ($n \ge 1$) over any finite field $F$
(\label{thm:hl-grm-master-split-point-count}). -/
theorem steinbergMotive_pointCount_specialAndProjLinear (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (Matrix.SpecialLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
      localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F) ∧
    (Nat.card (Matrix.ProjGenLinGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
      localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F) ∧
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) = slSteinbergPoly n (Fintype.card F) := by
  have hdim : reductiveDimFromDegrees (slInvariantDegrees n) = n ^ 2 - 1 :=
    reductiveDimFromDegrees_slInvariantDegrees hn
  have hsl :
      (Nat.card (Matrix.SpecialLinearGroup (Fin n) F) : ℚ) /
          (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F) := by
    rw [hdim, gross_pointCount_density_specialLinearGroup F hn,
      (steinbergMotive_localDensity_sl hn (Fintype.card F)).1]
  have hpgl :
      (Nat.card (Matrix.ProjGenLinGroup (Fin n) F) : ℚ) /
          (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F) := by
    rw [card_projGenLinGroup_eq_card_specialLinearGroup F hn]
    exact hsl
  exact ⟨hsl, hpgl, card_specialLinearGroup_eq_slSteinbergPoly F n⟩

/-- Steinberg--Gross point-count theorem for $\mathrm{Sp}_{2n}(F)$ in both `Fin n ⊕ Fin n` and flat
`Fin (2 * n)` matrix models over any finite field $F$
(\label{thm:hl-grm-master-split-point-count}). -/
theorem steinbergMotive_pointCount_symplectic (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (finiteSymplecticSubgroup F n) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F) ∧
    (Nat.card (finiteSymplecticSubgroupFin2n F n) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F) ∧
    (Nat.card (finiteSymplecticSubgroup F n) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F))⁻¹ := by
  have hdim : reductiveDimFromDegrees (spInvariantDegrees n) = n * (2 * n + 1) :=
    reductiveDimFromDegrees_spInvariantDegrees n
  have hsp :
      (Nat.card (finiteSymplecticSubgroup F n) : ℚ) /
          (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F) := by
    rw [hdim, gross_pointCount_density_finiteSymplecticSubgroup F n,
      steinbergMotive_localDensity_sp n (Fintype.card F)]
  have hspFlat :
      (Nat.card (finiteSymplecticSubgroupFin2n F n) : ℚ) /
          (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F) := by
    rw [hdim, gross_pointCount_density_finiteSymplecticSubgroupFin2n F n,
      steinbergMotive_localDensity_sp n (Fintype.card F)]
  exact ⟨hsp, hspFlat, hsp.trans (steinbergMotive_inv_localMotiveEulerFactor _ _).symm⟩

/-- Steinberg--Gross split classical point-count theorem unifying $\mathrm{GL}_n(F)$,
$\mathrm{SL}_n(F)$, $\mathrm{PGL}_n(F)$, and $\mathrm{Sp}_{2n}(F)$ over every finite field $F$
(\label{thm:hl-grm-master-split-point-count}). -/
theorem steinbergMotive_split_classical_pointCount (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (glInvariantDegrees n)) (Fintype.card F))⁻¹ ∧
    (Nat.card (Matrix.SpecialLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F))⁻¹ ∧
    (Nat.card (Matrix.ProjGenLinGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (slInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (slInvariantDegrees n)) (Fintype.card F))⁻¹ ∧
    (Nat.card (finiteSymplecticSubgroup F n) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (spInvariantDegrees n) =
      (localMotiveEulerFactor
        (splitReductiveMotive (spInvariantDegrees n)) (Fintype.card F))⁻¹ := by
  obtain ⟨_, hgl, _⟩ := steinbergMotive_pointCount_generalLinearGroup F n
  obtain ⟨hsl, hpgl, _⟩ := steinbergMotive_pointCount_specialAndProjLinear F hn
  obtain ⟨_, _, hsp⟩ := steinbergMotive_pointCount_symplectic F n
  exact ⟨hgl, hsl.trans (steinbergMotive_inv_localMotiveEulerFactor _ _).symm,
    hpgl.trans (steinbergMotive_inv_localMotiveEulerFactor _ _).symm, hsp⟩

/-- Coincidence of fundamental Weyl invariant degrees `spInvariantDegrees 1 = slInvariantDegrees 2 =
[2]` and of the split Gross motives $M_{\mathrm{Sp}_2} = M_{\mathrm{SL}_2}$
(\label{cor:hl-grm-sp2-sl2-coincidence}). -/
theorem steinbergMotive_spOne_eq_slTwo_motive :
    spInvariantDegrees 1 = slInvariantDegrees 2 ∧ spInvariantDegrees 1 = [2] ∧
      splitReductiveMotive (spInvariantDegrees 1) =
        splitReductiveMotive (slInvariantDegrees 2) ∧
      motiveBernoulliProduct (splitReductiveMotive (spInvariantDegrees 1)) = -1 / 12 := by
  have hdeg : spInvariantDegrees 1 = slInvariantDegrees 2 := rfl
  refine ⟨hdeg, rfl, congrArg splitReductiveMotive hdeg, ?_⟩
  rw [hdeg]
  exact motiveBernoulliProduct_slInvariantDegrees_two

/-- Group-level and motivic-level low-rank coincidence $\mathrm{Sp}_2(F) \simeq^* \mathrm{SL}_2(F)$:
over any commutative ring $R$ both symplectic models are multiplicatively isomorphic to
$\mathrm{SL}_2(R)$, and over any finite field $F$ their normalized point counts agree identically
with `localMotiveDensity (splitReductiveMotive [2]) (Fintype.card F)`
(\label{cor:hl-grm-sp2-sl2-coincidence}). -/
theorem steinbergMotive_spOne_slTwo_pointCount_coincidence (F : Type*) [Field F] [Fintype F] :
    Nonempty (finiteSymplecticSubgroup F 1 ≃* Matrix.SpecialLinearGroup (Fin 2) F) ∧
      Nonempty (finiteSymplecticSubgroupFin2n F 1 ≃* Matrix.SpecialLinearGroup (Fin 2) F) ∧
      Nat.card (finiteSymplecticSubgroup F 1) =
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) ∧
      (Nat.card (finiteSymplecticSubgroup F 1) : ℚ) / (Fintype.card F : ℚ) ^ 3 =
        localMotiveDensity (splitReductiveMotive [2]) (Fintype.card F) := by
  refine ⟨⟨finiteSymplecticSubgroupOneMulEquivSL2 F⟩,
    ⟨finiteSymplecticSubgroupFin2nOneMulEquivSL2 F⟩,
    Nat.card_congr (finiteSymplecticSubgroupOneMulEquivSL2 F).toEquiv, ?_⟩
  have hsp := (steinbergMotive_pointCount_symplectic F 1).1
  simpa [show reductiveDimFromDegrees (spInvariantDegrees 1) = 3 from rfl,
    show spInvariantDegrees 1 = [2] from rfl] using hsp

/-- Inert-place Steinberg--Gross point-count identity for `finiteUnitarySubgroup σ n` over any
finite quadratic Frobenius extension `(E, σ)` (`[IsFrobeniusInvolution σ q]`) in arbitrary
characteristic (including $\mathrm{char}(E) = 2$): when $\chi_E(q) = -1$,
`#U_n(E, σ) / q ^ dim = localMotiveDensity (unitaryGrossMotive χE n) q`
(\label{thm:hl-grm-unitary-split-inert-dichotomy}). -/
theorem steinbergMotive_pointCount_finiteUnitary_of_inert
    {E : Type*} [Field E] [Finite E] (σ : E ≃+* E) {q : ℕ} [IsFrobeniusInvolution σ q]
    {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) (hinert : χE (q : ZMod D) = -1) :
    (Nat.card (finiteUnitarySubgroup σ n) : ℚ) /
        (q : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList =
      localMotiveDensity (unitaryGrossMotive χE n) q ∧
    (Nat.card (finiteUnitarySubgroup σ n) : ℚ) /
        (q : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList =
      (localMotiveEulerFactor (unitaryGrossMotive χE n) q)⁻¹ := by
  have hdim : reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList = n ^ 2 := by
    rw [grossMotive_degreeList_unitaryGrossMotive, reductiveDimFromDegrees_glInvariantDegrees]
  have hdens :
      (Nat.card (finiteUnitarySubgroup σ n) : ℚ) /
          (q : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList =
        localMotiveDensity (unitaryGrossMotive χE n) q := by
    rw [hdim, gross_pointCount_density_finiteUnitarySubgroup σ n]
    exact (localMotiveDensity_unitaryGrossMotive_of_inert χE n q hinert).symm
  exact ⟨hdens, hdens.trans (steinbergMotive_inv_localMotiveEulerFactor _ _).symm⟩

/-- Split-place Steinberg--Gross point-count identity for `unitaryGrossMotive χE n`: over any finite
field $F$ with $\chi_E(|F|) = 1$, the motive density equals the normalized point count of
$\mathrm{GL}_n(F)$ (\label{thm:hl-grm-unitary-split-inert-dichotomy}). -/
theorem steinbergMotive_pointCount_generalLinear_of_split
    (F : Type*) [Field F] [Fintype F] {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    (hsplit : χE (Fintype.card F : ZMod D) = 1) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList =
      localMotiveDensity (unitaryGrossMotive χE n) (Fintype.card F) := by
  rw [grossMotive_degreeList_unitaryGrossMotive, reductiveDimFromDegrees_glInvariantDegrees,
    gross_pointCount_density_generalLinearGroup]
  exact (localMotiveDensity_unitaryGrossMotive_of_split χE n (Fintype.card F) hsplit).symm

/-- Unified Steinberg--Gross unramified prime dichotomy for outer unitary motives: for every
quadratic Dirichlet character `χE` modulo `D`, every prime `p` (`[Fact p.Prime]`) coprime to `D`,
and every rank `n : ℕ` (including residue characteristic $p = 2$), `localMotiveDensity
(unitaryGrossMotive χE n) p` equals the $\mathrm{GL}_n(\mathbb{F}_p)$ point-count density when
$\chi_E(p) = 1$ (split) and equals the `finiteUnitarySubgroup (galoisFrobeniusEquiv p 1) n`
point-count density over $\mathbb{F}_{p^2}/\mathbb{F}_p$ when $\chi_E(p) = -1$ (inert)
(\label{thm:hl-grm-unitary-split-inert-dichotomy}). -/
theorem steinbergMotive_unramified_prime_unitary_dichotomy {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) (p : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime p D) (n : ℕ) :
    (χE (p : ZMod D) = 1 ∧
        localMotiveDensity (unitaryGrossMotive χE n) p =
          (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : ℚ) /
            (p : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList) ∨
      (χE (p : ZMod D) = -1 ∧
        localMotiveDensity (unitaryGrossMotive χE n) p =
          (Nat.card (finiteUnitarySubgroup (galoisFrobeniusEquiv p 1) n) : ℚ) /
            (p : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList) := by
  rcases quadratic_apply_eq_one_or_neg_one_of_coprime hχ hcop with hsplit | hinert
  · left
    refine ⟨hsplit, ?_⟩
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hgl := steinbergMotive_pointCount_generalLinear_of_split (ZMod p) χE n (by rwa [hcard])
    rw [hcard] at hgl
    exact hgl.symm
  · right
    refine ⟨hinert, ?_⟩
    have hinert' : χE ((p ^ 1 : ℕ) : ZMod D) = -1 := by simpa using hinert
    have hu :=
      (steinbergMotive_pointCount_finiteUnitary_of_inert
        (galoisFrobeniusEquiv p 1) χE n hinert').1
    rw [pow_one] at hu
    exact hu.symm

/-! ### 3. Global $S$-Arithmetic Artin--Hecke $L$-Products and Ramified-vs-Unramified Bridge -/

/-- Exact unconditional identification of `localMotiveDensity (unitaryGrossMotive χE n) p` with
`unramifiedUnitaryDensity χE n p` and `grossUnitaryLocalDensity n p (χE p)`
(\label{thm:hl-grm-artin-hecke-bridge}). -/
theorem artinHecke_localMotiveDensity_eq_unramified {D : ℕ} (χE : DirichletCharacter ℚ D)
    (n p : ℕ) :
    localMotiveDensity (unitaryGrossMotive χE n) p = unramifiedUnitaryDensity χE n p ∧
      unramifiedUnitaryDensity χE n p =
        grossUnitaryLocalDensity n (p : ℚ) (χE (p : ZMod D)) := by
  refine ⟨?_, rfl⟩
  rw [localMotiveDensity_eq_prod, summands_unitaryGrossMotive, unramifiedUnitaryDensity_eq,
    List.map_map, ← prod_map_range'_one]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj0 : j ≠ 0 := Nat.ne_of_gt (List.left_le_of_mem_range' hj)
  dsimp only [Function.comp_def]
  rw [MulChar.pow_apply' χE hj0]

/-- Exact unconditional identification of `localMotiveEulerFactor (unitaryGrossMotive χE n) p` with
`localArtinHeckeLProduct χE n p` (\label{thm:hl-grm-artin-hecke-bridge}). -/
theorem artinHecke_localMotiveEulerFactor_eq_localLProduct {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    localMotiveEulerFactor (unitaryGrossMotive χE n) p = localArtinHeckeLProduct χE n p := by
  rw [localMotiveEulerFactor_def, localArtinHeckeLProduct_eq,
    (artinHecke_localMotiveDensity_eq_unramified χE n p).1]

/-- At every unramified prime $\gcd(p, D) = 1$ of a quadratic character `χE`, the Gross motive
density and Euler factor agree with `primitiveLocalEulerDensity` and `primitiveLocalLProduct`
(\label{thm:hl-grm-artin-hecke-bridge}). -/
theorem artinHecke_motive_eq_primitive_of_coprime {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ} (hcop : Nat.Coprime p D) :
    localMotiveDensity (unitaryGrossMotive χE n) p = primitiveLocalEulerDensity χE n p ∧
      localMotiveEulerFactor (unitaryGrossMotive χE n) p = primitiveLocalLProduct χE n p := by
  refine ⟨?_, ?_⟩
  · rw [(artinHecke_localMotiveDensity_eq_unramified χE n p).1,
      primitiveLocalEulerDensity_eq_unramified_of_coprime hχ n hcop]
  · rw [artinHecke_localMotiveEulerFactor_eq_localLProduct,
      primitiveLocalLProduct_eq_localArtinHecke_of_coprime hχ n hcop]

private lemma one_sub_zpow_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    (0 : ℚ) < 1 - (q : ℚ) ^ (-(j : ℤ)) := by
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpow : (2 : ℚ) ≤ (q : ℚ) ^ j :=
    le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hj)
      (pow_le_pow_left₀ (by norm_num) hq2 j)
  have hpos : (0 : ℚ) < (q : ℚ) ^ j := by linarith
  have hinv := (inv_le_inv₀ hpos (by norm_num : (0 : ℚ) < 2)).mpr hpow
  rw [zpow_neg, zpow_natCast]
  linarith

/-- Ennola inert-to-split local density ratio formula and strict inequality: for every $q \ge 2$
and rank $n \in \mathbb{N}$, the even-index Euler factors cancel identically so the ratio
$\delta_{\mathrm{U}_n}(q, -1) / \delta_{\mathrm{GL}_n}(q)$ equals the odd-index product
$\prod_{1 \le j \le n,\, j\text{ odd}} \frac{1 + q^{-j}}{1 - q^{-j}}$, which strictly exceeds $1$
for all $n \ge 1$ (\label{thm:hl-grm-artin-hecke-bridge}). -/
theorem artinHecke_inert_div_split_ratio {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    grossUnitaryLocalDensity n (q : ℚ) (-1) / grossGLDensity n (q : ℚ) =
        ∏ j ∈ (Finset.Icc 1 n).filter Odd,
          ((1 + (q : ℚ) ^ (-(j : ℤ))) / (1 - (q : ℚ) ^ (-(j : ℤ)))) ∧
      (1 ≤ n → 1 < grossUnitaryLocalDensity n (q : ℚ) (-1) / grossGLDensity n (q : ℚ)) := by
  have hformula : ∀ k : ℕ,
      grossUnitaryLocalDensity k (q : ℚ) (-1) / grossGLDensity k (q : ℚ) =
        ∏ j ∈ (Finset.Icc 1 k).filter Odd,
          ((1 + (q : ℚ) ^ (-(j : ℤ))) / (1 - (q : ℚ) ^ (-(j : ℤ)))) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      have hnotmem_filt : m + 1 ∉ (Finset.Icc 1 m).filter Odd := by
        simp only [Finset.mem_filter, hnotmem, false_and, not_false_eq_true]
      have hden_ne : 1 - (q : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) ≠ 0 :=
        ne_of_gt (one_sub_zpow_pos_of_two_le hq (Nat.le_add_left 1 m))
      rw [grossUnitaryLocalDensity_eq, grossGLDensity_eq] at ih ⊢
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, Finset.filter_insert]
      by_cases ho : Odd (m + 1)
      · simp only [ho, ↓reduceIte, Finset.prod_insert hnotmem_filt, ho.neg_one_pow]
        have hsign :
            (1 : ℚ) - -1 * (q : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) =
              1 + (q : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) := by ring
        rw [hsign, mul_div_mul_comm, ih]
      · have he : Even (m + 1) := Nat.not_odd_iff_even.mp ho
        simp only [ho, ↓reduceIte, he.neg_one_pow, one_mul]
        rw [mul_div_mul_left _ _ hden_ne, ih]
  refine ⟨hformula n, fun hn ↦ ?_⟩
  rw [hformula n]
  have h1mem : 1 ∈ (Finset.Icc 1 n).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, odd_one⟩
  have hterm_gt :
      ∀ j ∈ (Finset.Icc 1 n).filter Odd,
        (1 : ℚ) < (1 + (q : ℚ) ^ (-(j : ℤ))) / (1 - (q : ℚ) ^ (-(j : ℤ))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have hden_pos : (0 : ℚ) < 1 - (q : ℚ) ^ (-(j : ℤ)) := one_sub_zpow_pos_of_two_le hq hj1
    have hq_pos : (0 : ℚ) < (q : ℚ) := by
      have hq0 : 0 < q := by omega
      exact_mod_cast hq0
    have hz_pos : (0 : ℚ) < (q : ℚ) ^ (-(j : ℤ)) := zpow_pos hq_pos (-(j : ℤ))
    exact (one_lt_div hden_pos).mpr (by linarith)
  rw [← Finset.insert_erase h1mem, Finset.prod_insert (Finset.notMem_erase 1 _)]
  have hfirst : (1 : ℚ) < (1 + (q : ℚ) ^ (-((1 : ℕ) : ℤ))) / (1 - (q : ℚ) ^ (-((1 : ℕ) : ℤ))) :=
    hterm_gt 1 h1mem
  have hrest : (1 : ℚ) ≤
      ∏ j ∈ ((Finset.Icc 1 n).filter Odd).erase 1,
        ((1 + (q : ℚ) ^ (-(j : ℤ))) / (1 - (q : ℚ) ^ (-(j : ℤ)))) := by
    calc
      (1 : ℚ) = ∏ _j ∈ ((Finset.Icc 1 n).filter Odd).erase 1, (1 : ℚ) := by simp
      _ ≤ ∏ j ∈ ((Finset.Icc 1 n).filter Odd).erase 1,
            ((1 + (q : ℚ) ^ (-(j : ℤ))) / (1 - (q : ℚ) ^ (-(j : ℤ)))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
          (fun j hj ↦ le_of_lt (hterm_gt j (Finset.mem_of_mem_erase hj)))
  nlinarith

/-- Multiplicativity of `finiteArtinHeckeLProduct` across disjoint finite prime sets $S_1 \sqcup
S_2$ (\label{thm:hl-grm-s-arithmetic-ramified}). -/
theorem artinHecke_finiteLProduct_union_disjoint {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) :
    finiteArtinHeckeLProduct χE n (S₁ ∪ S₂) =
      finiteArtinHeckeLProduct χE n S₁ * finiteArtinHeckeLProduct χE n S₂ :=
  Finset.prod_union hdisj

/-- Over any finite set $S$ of unramified primes ($\gcd(p, D) = 1$), `finiteEulerDensity` and
`finiteArtinHeckeLProduct` coincide with the finite products of `localMotiveDensity` and
`localMotiveEulerFactor` of `unitaryGrossMotive χE n`
(\label{thm:hl-grm-s-arithmetic-ramified}). -/
theorem artinHecke_finiteProducts_eq_motive_of_coprime {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {S : Finset ℕ} (hcop : ∀ p ∈ S, Nat.Coprime p D) :
    finiteEulerDensity χE n S =
        ∏ p ∈ S, localMotiveDensity (unitaryGrossMotive χE n) p ∧
      finiteArtinHeckeLProduct χE n S =
        ∏ p ∈ S, localMotiveEulerFactor (unitaryGrossMotive χE n) p :=
  ⟨Finset.prod_congr rfl fun p hp ↦
      (artinHecke_motive_eq_primitive_of_coprime hχ n (hcop p hp)).1.symm,
    Finset.prod_congr rfl fun p hp ↦
      (artinHecke_motive_eq_primitive_of_coprime hχ n (hcop p hp)).2.symm⟩

/-- Global $S$-arithmetic Artin--Hecke multiplicativity, reciprocity, positivity, and lower bound
across disjoint finite sets of primes $S_1, S_2$ (\label{thm:hl-grm-s-arithmetic-ramified}). -/
theorem artinHecke_sArithmetic_global_laws {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (n : ℕ) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (hS₁ : ∀ p ∈ S₁, p.Prime) (hS₂ : ∀ p ∈ S₂, p.Prime) (localMod : ℕ → ℚ) :
    finiteEulerDensity χE n (S₁ ∪ S₂) =
        finiteEulerDensity χE n S₁ * finiteEulerDensity χE n S₂ ∧
      finiteArtinHeckeLProduct χE n (S₁ ∪ S₂) =
        finiteArtinHeckeLProduct χE n S₁ * finiteArtinHeckeLProduct χE n S₂ ∧
      sArithmeticModification (S₁ ∪ S₂) localMod =
        sArithmeticModification S₁ localMod * sArithmeticModification S₂ localMod ∧
      finiteEulerDensity χE n (S₁ ∪ S₂) * finiteArtinHeckeLProduct χE n (S₁ ∪ S₂) = 1 ∧
      0 < finiteArtinHeckeLProduct χE n S₁ ∧
      (1 / 2 : ℚ) ^ S₁.card ≤ finiteArtinHeckeLProduct χE n S₁ := by
  have hS_union : ∀ p ∈ S₁ ∪ S₂, p.Prime := fun p hp ↦
    (Finset.mem_union.mp hp).elim (hS₁ p) (hS₂ p)
  refine ⟨finiteEulerDensity_union_disjoint χE n hdisj,
    artinHecke_finiteLProduct_union_disjoint χE n hdisj,
    sArithmeticModification_union_disjoint hdisj localMod,
    finiteEulerDensity_mul_finiteArtinHeckeLProduct hχ n hS_union,
    Finset.prod_pos fun p hp ↦ (primitiveLocalLProduct_pos_and_gt_half hχ n (hS₁ p hp)).1, ?_⟩
  calc
    (1 / 2 : ℚ) ^ S₁.card = ∏ _p ∈ S₁, (1 / 2 : ℚ) := by simp
    _ ≤ ∏ p ∈ S₁, primitiveLocalLProduct χE n p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
        (fun p hp ↦ le_of_lt (primitiveLocalLProduct_pos_and_gt_half hχ n (hS₁ p hp)).2)

/-- Equality between the Eisenstein character `chiModThree` of `UnramifiedHermitianLift` and
`weylChiNegThree` of `WeylInvariantDegrees` (\label{thm:hl-grm-s-arithmetic-ramified}). -/
@[simp]
theorem artinHecke_chiModThree_eq_weylChiNegThree : chiModThree = weylChiNegThree := by
  ext x
  fin_cases x
  · rfl
  · rfl

/-- Equality between the Gaussian character `chiModFour` of `UnramifiedHermitianLift` and
`weylChiNegFour` of `WeylInvariantDegrees` (\label{thm:hl-grm-s-arithmetic-ramified}). -/
@[simp]
theorem artinHecke_chiModFour_eq_weylChiNegFour : chiModFour = weylChiNegFour := by
  ext x
  fin_cases x
  · rfl
  · rfl

/-- Ramified-prime discrepancy and symplectic half-rank collapse: when $\neg \mathrm{Coprime}\, p\,
D$, the imprimitive Gross motive density `localMotiveDensity (unitaryGrossMotive χE n) p` collapses
to $1$, whereas `primitiveLocalEulerDensity χE n p` equals the symplectic motive density
`localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p`, which is strictly $< 1$
for all $n \ge 2$ and $p \ge 2$ (\label{thm:hl-grm-s-arithmetic-ramified}). -/
theorem artinHecke_ramified_motive_discrepancy {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    {p : ℕ} (hram : ¬ Nat.Coprime p D) :
    localMotiveDensity (unitaryGrossMotive χE n) p = 1 ∧
      primitiveLocalEulerDensity χE n p =
        localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p ∧
      primitiveLocalEulerDensity χE n p /
          localMotiveDensity (unitaryGrossMotive χE n) p =
        localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p ∧
      (2 ≤ n → 2 ≤ p → primitiveLocalEulerDensity χE n p < 1) := by
  have himp : localMotiveDensity (unitaryGrossMotive χE n) p = 1 := by
    rw [(artinHecke_localMotiveDensity_eq_unramified χE n p).1,
      unramifiedUnitaryDensity_of_not_coprime χE n hram]
  have hprim : primitiveLocalEulerDensity χE n p =
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p := by
    rw [primitiveLocalEulerDensity_ramified_eq_half_prod χE n hram,
      steinbergMotive_localDensity_sp (n / 2) p]
  have hdiv : primitiveLocalEulerDensity χE n p /
        localMotiveDensity (unitaryGrossMotive χE n) p =
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees (n / 2))) p := by
    rw [(artinHecke_localMotiveDensity_eq_unramified χE n p).1,
      primitiveLocalEulerDensity_div_unramified_of_not_coprime χE n hram,
      steinbergMotive_localDensity_sp (n / 2) p]
  refine ⟨himp, hprim, hdiv, fun hn hp ↦ ?_⟩
  rw [primitiveLocalEulerDensity_ramified_eq_half_prod χE n hram]
  have h1mem : 1 ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.insert_erase h1mem, Finset.prod_insert (Finset.notMem_erase 1 _)]
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have hp0 : 0 < p := by omega
    exact_mod_cast hp0
  have hfirst_pos : (0 : ℚ) < 1 - (p : ℚ) ^ (-(2 * ((1 : ℕ) : ℤ))) :=
    one_sub_zpow_pos_of_two_le hp (by decide : 1 ≤ 2)
  have hfirst_lt : 1 - (p : ℚ) ^ (-(2 * ((1 : ℕ) : ℤ))) < 1 := by
    have hz : (0 : ℚ) < (p : ℚ) ^ (-(2 * ((1 : ℕ) : ℤ))) := zpow_pos hp_pos _
    linarith
  have hrest_le :
      ∏ m ∈ (Finset.Icc 1 (n / 2)).erase 1, (1 - (p : ℚ) ^ (-(2 * (m : ℤ)))) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun m hm ↦ ?_) (fun m _ ↦ ?_)
    · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)).1
      have hpos := one_sub_zpow_pos_of_two_le hp (show 1 ≤ 2 * m by omega)
      exact le_of_lt (by simpa [Nat.cast_mul] using hpos)
    · have hz : (0 : ℚ) < (p : ℚ) ^ (-(2 * (m : ℤ))) := zpow_pos hp_pos _
      linarith
  calc
    (1 - (p : ℚ) ^ (-(2 * ((1 : ℕ) : ℤ)))) *
        ∏ m ∈ (Finset.Icc 1 (n / 2)).erase 1, (1 - (p : ℚ) ^ (-(2 * (m : ℤ))))
      ≤ (1 - (p : ℚ) ^ (-(2 * ((1 : ℕ) : ℤ)))) * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (le_of_lt hfirst_pos)
    _ < 1 := by linarith

/-- Inert Hensel congruence comparison vs ramified Prasad--Braun modification: at the inert prime
$p = 3$ of $\mathbb{Q}(i)$, `braunLocalDensity` on `RamifiedQuadRing (ZMod 3) 1` agrees directly
with `localMotiveDensity (unitaryGrossMotive weylChiNegFour r) 3` and `#U_r(𝔽₉)/3^{r^2}` ($r = 1,
2$), whereas at the ramified primes $p = 2$ ($D = 4$) and $p = 3$ ($D = 3$) the stabilized Braun
densities require the nontrivial modification factors $\Lambda_{\mathrm{unim}}(4, 2) = 3$ and
$\Lambda_{\mathrm{unim}}(3, 2) = 2$ (\label{thm:hl-grm-s-arithmetic-ramified}). -/
theorem artinHecke_inert_vs_ramified_braun_comparison :
    braunLocalDensity 3 1 1
        (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 1)) =
      localMotiveDensity (unitaryGrossMotive weylChiNegFour 1) 3 ∧
    braunLocalDensity 3 1 1
        (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 1)) =
      localMotiveDensity (unitaryGrossMotive weylChiNegFour 2) 3 ∧
    localMotiveDensity (unitaryGrossMotive weylChiNegFour 2) 3 =
      (Nat.card (finiteUnitarySubgroup sigmaF9 2) : ℚ) / (3 : ℚ) ^ (2 ^ 2) ∧
    ramifiedMassFactor chiModFour 2 2
        (braunLocalDensity 2 2 1
          (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 2)) 1))) = 3 ∧
    ramifiedMassFactor chiModThree 2 3
        (braunLocalDensity 3 1 3
          (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 3))) = 2 := by
  obtain ⟨hb1, hb2⟩ := braunLocalDensity_gaussian_inert_mod3_eq_euler
  rw [artinHecke_chiModFour_eq_weylChiNegFour,
    ← (artinHecke_localMotiveDensity_eq_unramified weylChiNegFour 1 3).1] at hb1
  rw [artinHecke_chiModFour_eq_weylChiNegFour,
    ← (artinHecke_localMotiveDensity_eq_unramified weylChiNegFour 2 3).1] at hb2
  have hchi3 : weylChiNegFour ((3 : ℕ) : ZMod 4) = -1 := by
    rw [show ((3 : ℕ) : ZMod 4) = -1 by decide, chiNegFour_apply_neg_one]
  have hf9 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF9 weylChiNegFour 2 hchi3).1
  rw [grossMotive_degreeList_unitaryGrossMotive, reductiveDimFromDegrees_glInvariantDegrees] at hf9
  exact ⟨hb1, hb2, hf9.symm,
    ramifiedMassFactor_gaussian_rank2.1.trans ramifiedMassFactor_gaussian_rank2.2,
    ramifiedMassFactor_eisenstein_rank2.1.trans ramifiedMassFactor_eisenstein_rank2.2⟩

/-! ### 4. Gross's Theorem 4.1 Compact-Inner-Form Dichotomy & Consolidated Sharpness Suite -/

/-- Exact rank classification of `SatisfiesGrossCompactParity` for $\mathrm{GL}_n/\mathbb{Q}$:
satisfied if and only if $n \le 2$ (\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_compactParity_gl_iff (n : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (glInvariantDegrees n)) ↔ n ≤ 2 := by
  constructor
  · intro hsat
    by_contra hgt
    exact (glInvariantDegrees_parity_failure_and_zero_of_three_le (by omega)).1 hsat
  · exact satisfiesGrossCompactParity_glInvariantDegrees_le_two

/-- Exact rank classification of `SatisfiesGrossCompactParity` for $\mathrm{SL}_n/\mathbb{Q}$:
satisfied if and only if $n \le 2$ (\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_compactParity_sl_iff (n : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (slInvariantDegrees n)) ↔ n ≤ 2 := by
  constructor
  · intro hsat
    by_contra hgt
    exact (slInvariantDegrees_parity_failure_and_zero_of_three_le (by omega)).1 hsat
  · intro hn
    interval_cases n
    · exact satisfiesGrossCompactParity_splitReductiveMotive_of_even
        (by simp [slInvariantDegrees_eq])
    · exact satisfiesGrossCompactParity_splitReductiveMotive_of_even
        (by simp [slInvariantDegrees_eq])
    · exact satisfiesGrossCompactParity_splitReductiveMotive_of_even fun d hd ↦ by
        have hd2 : d = 2 := by simpa [slInvariantDegrees_eq] using hd
        exact Or.inr (hd2 ▸ even_two)

/-- Exact parity classification for $\mathrm{SO}_{2n}/\mathbb{Q}$ ($n \ge 2$):
`SatisfiesGrossCompactParity (splitReductiveMotive (soEvenInvariantDegrees n))` holds if and only
if $n$ is even ($D_{2k}$, where $\mathrm{SO}(4k)$ has compact real form of equal rank)
(\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_compactParity_soEven_iff {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesGrossCompactParity (splitReductiveMotive (soEvenInvariantDegrees n)) ↔ Even n := by
  constructor
  · intro hsat
    by_contra hnot_even
    rcases Nat.not_even_iff_odd.mp hnot_even with ⟨k, rfl⟩
    exact (soEvenInvariantDegrees_odd_parity_failure_and_zero (by omega)).1 hsat
  · rintro ⟨k, rfl⟩
    rw [show k + k = 2 * k by ring]
    exact satisfiesGrossCompactParity_soEvenInvariantDegrees_two_mul k

/-- Exact sign classification for outer unitary motives ($D > 1$, $n \ge 1$):
`SatisfiesGrossCompactParity (unitaryGrossMotive χE n)` holds if and only if $\chi_E(-1) = -1$
(imaginary quadratic extension) (\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_compactParity_unitary_iff {D : ℕ} [NeZero D] (hD : 1 < D)
    (χE : DirichletCharacter ℚ D) {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesGrossCompactParity (unitaryGrossMotive χE n) ↔ χE (-1) = -1 := by
  constructor
  · intro hsat
    have hsq : (χE (-1)) ^ 2 = 1 := by
      rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact False.elim
        ((real_quadratic_unitaryGrossMotive_parity_failure_and_zero hD χE h1 hn).1 hsat)
    · exact hm1
  · exact fun hm1 ↦ satisfiesGrossCompactParity_unitaryGrossMotive χE hm1 n

/-- Complete Gross Theorem 4.1 parity table across the five split exceptional groups $G_2, F_4,
E_6, E_7, E_8$ and split classical families $B_n, C_n$
(\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_compactParity_exceptional_and_symplectic (n : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (spInvariantDegrees n)) ∧
      SatisfiesGrossCompactParity (splitReductiveMotive (soOddInvariantDegrees n)) ∧
      SatisfiesGrossCompactParity (splitReductiveMotive g2InvariantDegrees) ∧
      SatisfiesGrossCompactParity (splitReductiveMotive f4InvariantDegrees) ∧
      ¬ SatisfiesGrossCompactParity (splitReductiveMotive e6InvariantDegrees) ∧
      motiveBernoulliProduct (splitReductiveMotive e6InvariantDegrees) = 0 ∧
      SatisfiesGrossCompactParity (splitReductiveMotive e7InvariantDegrees) ∧
      SatisfiesGrossCompactParity (splitReductiveMotive e8InvariantDegrees) :=
  ⟨satisfiesGrossCompactParity_spInvariantDegrees n,
    satisfiesGrossCompactParity_soOddInvariantDegrees n,
    satisfiesGrossCompactParity_g2InvariantDegrees,
    satisfiesGrossCompactParity_f4InvariantDegrees,
    e6InvariantDegrees_parity_failure_and_zero.1,
    e6InvariantDegrees_parity_failure_and_zero.2,
    satisfiesGrossCompactParity_e7InvariantDegrees,
    satisfiesGrossCompactParity_e8InvariantDegrees⟩

/-- Exact motivic decomposition $M_{\mathrm{SO}_4} = M_{\mathrm{SL}_2} \oplus M_{\mathrm{SL}_2}$
reflecting the classical isogeny $\mathrm{SO}_4 \sim \mathrm{SL}_2 \times \mathrm{SL}_2$, together
with nonvanishing rational Bernoulli $L$-values for $\mathrm{SO}_4$ ($1/144$) and $G_2$ ($1/3024$)
(\label{thm:hl-grm-compact-parity-classification}). -/
theorem classicalMotive_soFour_isogeny_and_g2_bernoulli :
    splitReductiveMotive (soEvenInvariantDegrees 2) =
        (splitReductiveMotive (slInvariantDegrees 2)).directSum
          (splitReductiveMotive (slInvariantDegrees 2)) ∧
      motiveBernoulliProduct (splitReductiveMotive (soEvenInvariantDegrees 2)) = 1 / 144 ∧
      motiveBernoulliProduct (splitReductiveMotive g2InvariantDegrees) = 1 / 3024 := by
  have hso4 :
      splitReductiveMotive (soEvenInvariantDegrees 2) =
        (splitReductiveMotive (slInvariantDegrees 2)).directSum
          (splitReductiveMotive (slInvariantDegrees 2)) := rfl
  have hb_so4 :
      motiveBernoulliProduct (splitReductiveMotive (soEvenInvariantDegrees 2)) = 1 / 144 := by
    rw [hso4, grossMotive_motiveBernoulliProduct_directSum,
      motiveBernoulliProduct_slInvariantDegrees_two]
    norm_num
  have hb_g2 : motiveBernoulliProduct (splitReductiveMotive g2InvariantDegrees) = 1 / 3024 := by
    have hb5 : _root_.bernoulli' 5 = 0 :=
      _root_.bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
    have hb6 : _root_.bernoulli' 6 = 1 / 42 := by
      have hrec := _root_.sum_bernoulli' 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrec
      rw [show Nat.choose 7 0 = 1 by decide, show Nat.choose 7 1 = 7 by decide,
        show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide,
        show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide,
        show Nat.choose 7 6 = 7 by decide, _root_.bernoulli'_zero, _root_.bernoulli'_one,
        _root_.bernoulli'_two, _root_.bernoulli'_three, _root_.bernoulli'_four, hb5] at hrec
      norm_num at hrec
      linarith
    have hg2 : g2InvariantDegrees = [2, 6] := rfl
    rw [hg2, motiveBernoulliProduct_def, summands_splitReductiveMotive]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      DirichletCharacter.generalizedBernoulli_modOne, Algebra.algebraMap_self, RingHom.id_apply,
      bernoulli'_two, hb6]
    norm_num
  exact ⟨hso4, hb_so4, hb_g2⟩

/-- Sharpness 1 (non-field congruence ring $\mathbb{Z}/4\mathbb{Z}$): for every $n \ge 1$,
$|\mathrm{GL}_n(\mathbb{Z}/4\mathbb{Z})|$ strictly violates `glSteinbergPoly n 4`, and its
$4^{n^2}$-normalized point-count density equals the mod-$2$ motive density
`localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 2`, which is strictly smaller
than `localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 4`
(\label{thm:hl-grm-hypothesis-sharpness-suite}). -/
theorem classicalMotive_sharpness_zmod_four {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) <
        glSteinbergPoly n (Fintype.card (ZMod 4)) ∧
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) : ℚ) /
          (Fintype.card (ZMod 4) : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 2 ∧
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) : ℚ) /
          (Fintype.card (ZMod 4) : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) <
        localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 4 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt_card :
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) <
        glSteinbergPoly n (Fintype.card (ZMod 4)) := by
    rw [← prod_range_sub_pow_eq_glSteinbergPoly]
    exact card_generalLinearGroup_zmod_four_lt_steinberg hn
  have hdens_eq :
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) : ℚ) /
          (Fintype.card (ZMod 4) : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
        localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 2 := by
    rw [card_generalLinearGroup_zmod_four n, ZMod.card 4,
      reductiveDimFromDegrees_glInvariantDegrees, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : ((4 : ℕ) : ℚ) ^ (n ^ 2) = (2 : ℚ) ^ (n ^ 2) * (2 : ℚ) ^ (n ^ 2) := by
      rw [← mul_pow]
      norm_num
    rw [h4, mul_div_mul_left _ _ (pow_ne_zero (n ^ 2) (by norm_num : (2 : ℚ) ≠ 0))]
    have hgl2 := (steinbergMotive_pointCount_generalLinearGroup (ZMod 2) n).1
    rwa [ZMod.card 2, reductiveDimFromDegrees_glInvariantDegrees] at hgl2
  have hdens_lt :
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) : ℚ) /
          (Fintype.card (ZMod 4) : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) <
        localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 4 := by
    have hlt_q :
        (Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) : ℚ) <
          (glSteinbergPoly n 4 : ℚ) := by
      rw [ZMod.card 4] at hlt_card
      exact_mod_cast hlt_card
    have hstein4 :
        (glSteinbergPoly n 4 : ℚ) / (4 : ℚ) ^ (n ^ 2) =
          localMotiveDensity (splitReductiveMotive (glInvariantDegrees n)) 4 := by
      have hcard_f4 : Fintype.card QuadFieldF4 = 4 := QuadFieldF4.card_eq
      have hgl_f4 := (steinbergMotive_pointCount_generalLinearGroup QuadFieldF4 n).1
      have hord_f4 := (steinbergMotive_pointCount_generalLinearGroup QuadFieldF4 n).2.2
      rw [hord_f4, hcard_f4, reductiveDimFromDegrees_glInvariantDegrees] at hgl_f4
      exact hgl_f4
    rw [ZMod.card 4, reductiveDimFromDegrees_glInvariantDegrees, ← hstein4]
    exact div_lt_div_of_pos_right hlt_q (pow_pos (by norm_num : (0 : ℚ) < 4) (n ^ 2))
  exact ⟨hlt_card, hdens_eq, hdens_lt⟩

/-- Consolidated sharpness suite for the quadratic Frobenius involution hypothesis, the
alternating-form even-dimension hypothesis, and the spectral temperedness hypothesis
(\label{thm:hl-grm-hypothesis-sharpness-suite}). -/
theorem classicalMotive_sharpness_involution_alternating_tempered :
    Nat.card (finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1) ≠ 3 + 1 ∧
      (Nat.card (finiteUnitarySubgroup (RingEquiv.refl (ZMod 3)) 1) : ℚ) / 3 ≠
        localMotiveDensity (unitaryGrossMotive weylChiNegFour 1) 3 ∧
      (∀ (F : Type*) [Field F] (n : ℕ) (B : LinearMap.BilinForm F (Fin (2 * n + 1) → F)),
        B.IsAlt → ¬ B.Nondegenerate) ∧
      (∃ B : LinearMap.BilinForm (ZMod 2) (Fin 1 → ZMod 2),
        (∀ u v, B u v = -B v u) ∧ B.Nondegenerate ∧ ¬ B.IsAlt) ∧
      (∀ {n p : ℕ}, 1 ≤ n → p.Prime →
        generalizedLocalEulerDensity (fun j ↦ (p : ℚ) ^ j) n p = 0) := by
  refine ⟨card_finiteUnitarySubgroup_refl_zmod3_one_ne_four, ?_,
    fun F _ n B hAlt ↦ not_nondegenerate_of_isAlt_odd n B hAlt,
    exists_skew_nondegenerate_zmod_two_fin_one,
    fun hn hp ↦ generalizedLocalEulerDensity_prime_pow_eq_zero hn hp⟩
  rw [card_finiteUnitarySubgroup_refl_zmod3_one]
  have hchi3 : weylChiNegFour ((3 : ℕ) : ZMod 4) = -1 := by
    rw [show ((3 : ℕ) : ZMod 4) = -1 by decide, chiNegFour_apply_neg_one]
  have hd3 : localMotiveDensity (unitaryGrossMotive weylChiNegFour 1) 3 =
      ∏ j ∈ Finset.Icc 1 1, (1 - (-1 : ℚ) ^ j * (3 : ℚ) ^ (-(j : ℤ))) :=
    localMotiveDensity_unitaryGrossMotive_of_inert weylChiNegFour 1 3 hchi3
  rw [hd3]
  norm_num

/-- Concrete motivic local densities and Artin--Tate Euler factors for split linear and symplectic
groups over $\mathbb{F}_2$ and $\mathbb{F}_3$, matching the exact matrix-group cardinalities
(\label{cor:hl-grm-concrete-finite-field-witnesses}). -/
theorem classicalMotive_eval_split_f2_f3 :
    localMotiveDensity (splitReductiveMotive (glInvariantDegrees 2)) 2 = 3 / 8 ∧
      localMotiveEulerFactor (splitReductiveMotive (glInvariantDegrees 2)) 2 = 8 / 3 ∧
      localMotiveDensity (splitReductiveMotive (glInvariantDegrees 3)) 2 = 21 / 64 ∧
      localMotiveDensity (splitReductiveMotive (glInvariantDegrees 2)) 3 = 16 / 27 ∧
      localMotiveDensity (splitReductiveMotive (slInvariantDegrees 2)) 3 = 8 / 9 ∧
      localMotiveEulerFactor (splitReductiveMotive (slInvariantDegrees 2)) 3 = 9 / 8 ∧
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees 1)) 2 = 3 / 4 ∧
      localMotiveDensity (splitReductiveMotive (spInvariantDegrees 2)) 2 = 45 / 64 ∧
      localMotiveEulerFactor (splitReductiveMotive (spInvariantDegrees 2)) 2 = 64 / 45 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hgl2_2 : localMotiveDensity (splitReductiveMotive (glInvariantDegrees 2)) 2 = 3 / 8 := by
    have h := (steinbergMotive_pointCount_generalLinearGroup (ZMod 2) 2).1
    rw [card_generalLinearGroup_fin_two_zmod_two, ZMod.card 2,
      reductiveDimFromDegrees_glInvariantDegrees] at h
    norm_num at h
    exact h.symm
  have hgl3_2 : localMotiveDensity (splitReductiveMotive (glInvariantDegrees 3)) 2 = 21 / 64 := by
    have h := (steinbergMotive_pointCount_generalLinearGroup (ZMod 2) 3).1
    rw [card_generalLinearGroup_fin_three_zmod_two, ZMod.card 2,
      reductiveDimFromDegrees_glInvariantDegrees] at h
    norm_num at h
    exact h.symm
  have hgl2_3 : localMotiveDensity (splitReductiveMotive (glInvariantDegrees 2)) 3 = 16 / 27 := by
    have h := (steinbergMotive_pointCount_generalLinearGroup (ZMod 3) 2).1
    rw [card_generalLinearGroup_fin_two_zmod_three, ZMod.card 3,
      reductiveDimFromDegrees_glInvariantDegrees] at h
    norm_num at h
    exact h.symm
  have hsl2_3 : localMotiveDensity (splitReductiveMotive (slInvariantDegrees 2)) 3 = 8 / 9 := by
    have h := (steinbergMotive_pointCount_specialAndProjLinear (ZMod 3) (by decide : 1 ≤ 2)).2.1
    rw [card_projGenLinGroup_fin_two_zmod_three, ZMod.card 3,
      reductiveDimFromDegrees_slInvariantDegrees (by decide : 1 ≤ 2)] at h
    norm_num at h
    exact h.symm
  have hsp1_2 : localMotiveDensity (splitReductiveMotive (spInvariantDegrees 1)) 2 = 3 / 4 := by
    have h := (steinbergMotive_pointCount_symplectic (ZMod 2) 1).1
    rw [card_finiteSymplecticSubgroup_zmod_two_one, ZMod.card 2,
      reductiveDimFromDegrees_spInvariantDegrees] at h
    norm_num at h
    exact h.symm
  have hsp2_2 : localMotiveDensity (splitReductiveMotive (spInvariantDegrees 2)) 2 = 45 / 64 := by
    have h := (steinbergMotive_pointCount_symplectic (ZMod 2) 2).1
    rw [card_finiteSymplecticSubgroup_zmod_two_two, ZMod.card 2,
      reductiveDimFromDegrees_spInvariantDegrees] at h
    norm_num at h
    exact h.symm
  refine ⟨hgl2_2, ?_, hgl3_2, hgl2_3, hsl2_3, ?_, hsp1_2, hsp2_2, ?_⟩
  · rw [localMotiveEulerFactor_def, hgl2_2]
    norm_num
  · rw [localMotiveEulerFactor_def, hsl2_3]
    norm_num
  · rw [localMotiveEulerFactor_def, hsp2_2]
    norm_num

/-- Concrete inert unitary Gross motive densities and Euler factors over `QuadFieldF4`
($\mathbb{F}_4/\mathbb{F}_2$, inert prime $p = 2$ of $\mathbb{Q}(\sqrt{-3})$) and `QuadFieldF9`
($\mathbb{F}_9/\mathbb{F}_3$, inert prime $p = 3$ of $\mathbb{Q}(i)$)
(\label{cor:hl-grm-concrete-finite-field-witnesses}). -/
theorem classicalMotive_eval_unitary_f4_f9 :
    localMotiveDensity (unitaryGrossMotive weylChiNegThree 1) 2 = 3 / 2 ∧
      localMotiveDensity (unitaryGrossMotive weylChiNegThree 2) 2 = 9 / 8 ∧
      localMotiveEulerFactor (unitaryGrossMotive weylChiNegThree 2) 2 = 8 / 9 ∧
      localMotiveDensity (unitaryGrossMotive weylChiNegThree 3) 2 = 81 / 64 ∧
      localMotiveDensity (unitaryGrossMotive weylChiNegFour 1) 3 = 4 / 3 ∧
      localMotiveDensity (unitaryGrossMotive weylChiNegFour 2) 3 = 32 / 27 ∧
      localMotiveEulerFactor (unitaryGrossMotive weylChiNegFour 2) 3 = 27 / 32 := by
  have hchi2 : weylChiNegThree ((2 : ℕ) : ZMod 3) = -1 := by
    rw [show ((2 : ℕ) : ZMod 3) = -1 by decide, chiNegThree_apply_neg_one]
  have hchi3 : weylChiNegFour ((3 : ℕ) : ZMod 4) = -1 := by
    rw [show ((3 : ℕ) : ZMod 4) = -1 by decide, chiNegFour_apply_neg_one]
  have hf4_1 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF4 weylChiNegThree 1 hchi2).1
  rw [card_finiteUnitarySubgroup_F4_one, grossMotive_degreeList_unitaryGrossMotive,
    reductiveDimFromDegrees_glInvariantDegrees] at hf4_1
  have hf4_2 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF4 weylChiNegThree 2 hchi2).1
  rw [card_finiteUnitarySubgroup_F4_two, grossMotive_degreeList_unitaryGrossMotive,
    reductiveDimFromDegrees_glInvariantDegrees] at hf4_2
  have hf4_3 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF4 weylChiNegThree 3 hchi2).1
  rw [card_finiteUnitarySubgroup_F4_three, grossMotive_degreeList_unitaryGrossMotive,
    reductiveDimFromDegrees_glInvariantDegrees] at hf4_3
  have hf9_1 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF9 weylChiNegFour 1 hchi3).1
  rw [card_finiteUnitarySubgroup_F9_one, grossMotive_degreeList_unitaryGrossMotive,
    reductiveDimFromDegrees_glInvariantDegrees] at hf9_1
  have hf9_2 :=
    (steinbergMotive_pointCount_finiteUnitary_of_inert sigmaF9 weylChiNegFour 2 hchi3).1
  rw [card_finiteUnitarySubgroup_F9_two, grossMotive_degreeList_unitaryGrossMotive,
    reductiveDimFromDegrees_glInvariantDegrees] at hf9_2
  have hd4_2 : localMotiveDensity (unitaryGrossMotive weylChiNegThree 2) 2 = 9 / 8 := by linarith
  have hd9_2 : localMotiveDensity (unitaryGrossMotive weylChiNegFour 2) 3 = 32 / 27 := by linarith
  refine ⟨by linarith, hd4_2, ?_, by linarith, by linarith, hd9_2, ?_⟩
  · rw [localMotiveEulerFactor_def, hd4_2]
    norm_num
  · rw [localMotiveEulerFactor_def, hd9_2]
    norm_num

/-- General prime-power finite unitary density formula over `GaloisField p (2 * k)` (`k ≠ 0`) in
arbitrary prime characteristic `p`, bridged directly to `grossUnitaryLocalDensity` and
`unitaryGrossMotive` (\label{cor:hl-grm-concrete-finite-field-witnesses}). -/
theorem classicalMotive_eval_unitary_galoisField (p k : ℕ) [Fact p.Prime] [NeZero k] (n : ℕ) :
    (Nat.card (finiteUnitarySubgroup (galoisFrobeniusEquiv p k) n) : ℚ) /
        ((p ^ k : ℕ) : ℚ) ^ reductiveDimFromDegrees (glInvariantDegrees n) =
      grossUnitaryLocalDensity n ((p ^ k : ℕ) : ℚ) (-1) ∧
    ∀ {D : ℕ} (χE : DirichletCharacter ℚ D),
      χE ((p ^ k : ℕ) : ZMod D) = -1 →
      (Nat.card (finiteUnitarySubgroup (galoisFrobeniusEquiv p k) n) : ℚ) /
          ((p ^ k : ℕ) : ℚ) ^ reductiveDimFromDegrees (unitaryGrossMotive χE n).degreeList =
        localMotiveDensity (unitaryGrossMotive χE n) (p ^ k) := by
  refine ⟨?_, fun χE hinert ↦
    (steinbergMotive_pointCount_finiteUnitary_of_inert
      (galoisFrobeniusEquiv p k) χE n hinert).1⟩
  rw [reductiveDimFromDegrees_glInvariantDegrees,
    gross_pointCount_density_finiteUnitarySubgroup (galoisFrobeniusEquiv p k) n,
    grossUnitaryLocalDensity_eq]

end NumberTheory.HermitianLattices
