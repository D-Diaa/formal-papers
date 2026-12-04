module

public import TauCeti.RingTheory.Deformation.ArtinLocalAlg
public import TauCeti.RingTheory.Polynomial.Truncated.Basic

import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Truncated Polynomial Artinian Local Algebras and Canonical Small Extensions

Over any field $k$, the truncated polynomial algebra $k[t]/(t^n)$ (`AdjoinRoot ((X : k[X]) ^ n)`
for $n \ne 0$), augmented by sending the nilpotent generator $t$ to $0$, forms an Artinian local
augmented $k$-algebra in `TauCeti.Deformation.ArtinLocalAlg k k`. Its low-degree quotients furnish
the standard test small extensions $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$ and
$k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$ separating Schlessinger's condition $(H_4)$ from
$(H_1) + (H_2) + (H_3)$ and witnessing nontrivial Mazur lifting obstructions.

## Main declarations

* `TauCeti.Deformation.ArtinLocalAlg.isArtinianRing_adjoinRoot_X_pow`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPoly`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPoly_augmentation_mk`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPoly_augmentation_of`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPoly_augmentation_root`,
  `TauCeti.Deformation.ArtinLocalAlg.root_mem_maximalIdeal_truncatedPoly`:
  Artinian local augmented $k$-algebra structure on $k[t]/(t^n)$ for $n \ne 0$ and augmentation
  evaluations.
* `TauCeti.Deformation.ArtinLocalAlg.coeff_eq_of_adjoinRoot_mk_X_pow_eq`,
  `TauCeti.Deformation.ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three`,
  `TauCeti.Deformation.ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero`,
  `TauCeti.Deformation.ArtinLocalAlg.adjoinRoot_X_cube_decompose`,
  `TauCeti.Deformation.ArtinLocalAlg.adjoinRoot_X_cube_aug_zero_mul_root_sq`:
  monomial basis decomposition $a + bt + ct^2$ and maximal-ideal annihilation of $t^2$ in
  $k[t]/(t^3)$.
* `TauCeti.Deformation.ArtinLocalAlg.truncatedPolyCubeToSq`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPolyCubeToSq_surjective`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_truncatedPolyCubeToSq`:
  the canonical small extension $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$.
* `TauCeti.Deformation.ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom`,
  `TauCeti.Deformation.ArtinLocalAlg.ker_adjoinRootCubeToDualNumbersAlgHom`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPolyCubeToDualNumbers`,
  `TauCeti.Deformation.ArtinLocalAlg.truncatedPolyCubeToDualNumbers_surjective`,
  `TauCeti.Deformation.ArtinLocalAlg.isSmallExtension_truncatedPolyCubeToDualNumbers`:
  the canonical small extension $k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$ sending $t$ to
  $\varepsilon$.
-/

public section

open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt Polynomial

namespace TauCeti.Deformation.ArtinLocalAlg

universe u

/-! ### General truncated polynomial objects `k[t]/(t^n)` -/

/-- Over any field $k$, the truncated polynomial algebra `AdjoinRoot ((X : k[X]) ^ n)` is finite
over $k$ and therefore Artinian. -/
theorem isArtinianRing_adjoinRoot_X_pow (k : Type u) [Field k] (n : ℕ) :
    IsArtinianRing (AdjoinRoot ((X : k[X]) ^ n)) :=
  have := (monic_X_pow (R := k) n).finite_adjoinRoot
  .of_finite k _

attribute [local instance] isArtinianRing_adjoinRoot_X_pow

/-- Two polynomials with equal residue classes modulo $X^n$ agree on all coefficients of degree
strictly less than $n$. -/
theorem coeff_eq_of_adjoinRoot_mk_X_pow_eq {k : Type u} [Field k] {n : ℕ} {p q : k[X]}
    (h : AdjoinRoot.mk ((X : k[X]) ^ n) p = AdjoinRoot.mk ((X : k[X]) ^ n) q)
    {i : ℕ} (hi : i < n) :
    p.coeff i = q.coeff i := by
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_mk.mp h
  have hsub := congrArg (fun f : k[X] ↦ f.coeff i) hr
  simpa [coeff_sub, coeff_X_pow_mul', not_le.mpr hi, sub_eq_zero] using hsub

/-- The truncated polynomial algebra $k[t]/(t^n)$ (`AdjoinRoot ((X : k[X]) ^ n)` for $n \ne 0$)
augmented by $t \mapsto 0$, as an object of `ArtinLocalAlg k k`. -/
@[expose] noncomputable def truncatedPoly (k : Type u) [Field k] (n : ℕ) [NeZero n] :
    ArtinLocalAlg k k :=
  mk' (AdjoinRoot ((X : k[X]) ^ n))
    (AdjoinRoot.liftAlgHom _ (AlgHom.id k k) 0 (by simp [NeZero.ne n]))
    fun c ↦ ⟨AdjoinRoot.of _ c, by simp⟩

/-- The augmentation of `truncatedPoly k n` maps `AdjoinRoot.mk (X ^ n) p` to its constant term
`p.coeff 0`. -/
@[simp, grind =] theorem truncatedPoly_augmentation_mk {k : Type u} [Field k] (n : ℕ) [NeZero n]
    (p : k[X]) :
    (truncatedPoly k n).augmentation (AdjoinRoot.mk ((X : k[X]) ^ n) p) = p.coeff 0 :=
  (DFunLike.congr_fun (augmentation_mk' (AdjoinRoot ((X : k[X]) ^ n))
    (AdjoinRoot.liftAlgHom ((X : k[X]) ^ n) (AlgHom.id k k) 0 (by simp [NeZero.ne n])) _)
    (AdjoinRoot.mk ((X : k[X]) ^ n) p)).trans <|
    (AdjoinRoot.liftAlgHom_mk _ _ _ _ p).trans (by rw [Polynomial.eval₂_at_zero]; rfl)

/-- The augmentation of `truncatedPoly k n` acts as the identity on scalar elements
`AdjoinRoot.of (X ^ n) c`. -/
@[simp, grind =] theorem truncatedPoly_augmentation_of {k : Type u} [Field k] (n : ℕ) [NeZero n]
    (c : k) :
    (truncatedPoly k n).augmentation (AdjoinRoot.of ((X : k[X]) ^ n) c) = c := by
  rw [← AdjoinRoot.mk_C, truncatedPoly_augmentation_mk, coeff_C_zero]

/-- The augmentation of `truncatedPoly k n` sends the canonical generator `AdjoinRoot.root (X ^ n)`
to `0`. -/
@[simp, grind =] theorem truncatedPoly_augmentation_root {k : Type u} [Field k] (n : ℕ) [NeZero n] :
    (truncatedPoly k n).augmentation (AdjoinRoot.root ((X : k[X]) ^ n)) = 0 := by
  rw [← AdjoinRoot.mk_X, truncatedPoly_augmentation_mk, coeff_X_zero]

/-- The canonical generator `AdjoinRoot.root (X ^ n)` belongs to the maximal ideal of
`truncatedPoly k n`. -/
theorem root_mem_maximalIdeal_truncatedPoly (k : Type u) [Field k] (n : ℕ) [NeZero n] :
    (AdjoinRoot.root ((X : k[X]) ^ n) : (truncatedPoly k n).obj.left) ∈
      maximalIdeal (truncatedPoly k n).obj.left :=
  augmentation_eq_zero_iff.mp (truncatedPoly_augmentation_root n)

/-! ### Basis decomposition and nilpotent identities in `k[t]/(t^3)` -/

/-- In `AdjoinRoot ((X : k[X]) ^ 3)`, the cube of the canonical generator vanishes. -/
theorem adjoinRoot_X_cube_root_pow_three (k : Type u) [Field k] :
    (AdjoinRoot.root ((X : k[X]) ^ 3)) ^ 3 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- In `AdjoinRoot ((X : k[X]) ^ 3)` over any field $k$, the square of the canonical generator is
nonzero. -/
theorem adjoinRoot_X_cube_root_sq_ne_zero (k : Type u) [Field k] :
    (AdjoinRoot.root ((X : k[X]) ^ 3)) ^ 2 ≠ 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 3) (pow_ne_zero 2 X_ne_zero) (by simp)

/-- Every element of `AdjoinRoot ((X : k[X]) ^ 3)` decomposes as $a + bt + ct^2$ in the monomial
basis $\{1, t, t^2\}$. -/
theorem adjoinRoot_X_cube_decompose {k : Type u} [Field k] (x : AdjoinRoot ((X : k[X]) ^ 3)) :
    ∃ a b c : k, x = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root ((X : k[X]) ^ 3) +
      AdjoinRoot.of _ c * AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2 := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    refine ⟨p.coeff 0, p.coeff 1, p.coeff 2, ?_⟩
    have hdvd : X ^ 3 ∣ p - (C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      interval_cases d <;> simp
    have hmk := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_sub, sub_eq_zero] at hmk
    rw [hmk]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

/-- Any element $m \in k[t]/(t^3)$ of augmentation zero annihilates $t^2$. -/
theorem adjoinRoot_X_cube_aug_zero_mul_root_sq {k : Type u} [Field k]
    {m : AdjoinRoot ((X : k[X]) ^ 3)} (hm : (truncatedPoly k 3).augmentation m = 0) :
    m * AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2 = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective m
  obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr (by simpa using hm : p.coeff 0 = 0)
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_zero]
  exact ⟨q, by ring⟩

/-! ### The small extension `truncatedPoly k 3 ⟶ truncatedPoly k 2` -/

/-- Canonical surjective morphism $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$ in `ArtinLocalAlg k k`
sending the class of $t$ to the class of $t$. -/
noncomputable def truncatedPolyCubeToSq (k : Type u) [Field k] :
    truncatedPoly k 3 ⟶ truncatedPoly k 2 :=
  homMk' (A := truncatedPoly k 3) (B := truncatedPoly k 2)
    (AdjoinRoot.algHomOfDvd k ((X : k[X]) ^ 3) ((X : k[X]) ^ 2) (pow_dvd_pow X (by decide)))
    (AdjoinRoot.algHom_ext <| by
      change (truncatedPoly k 2).augmentation
          (AdjoinRoot.algHomOfDvd k ((X : k[X]) ^ 3) ((X : k[X]) ^ 2)
            (pow_dvd_pow X (by decide)) (AdjoinRoot.root ((X : k[X]) ^ 3))) =
        (truncatedPoly k 3).augmentation (AdjoinRoot.root ((X : k[X]) ^ 3))
      rw [AdjoinRoot.algHomOfDvd_root, truncatedPoly_augmentation_root,
        truncatedPoly_augmentation_root])

/-- Evaluation of `truncatedPolyCubeToSq` on polynomial residue classes. -/
@[simp, grind =] theorem truncatedPolyCubeToSq_mk {k : Type u} [Field k] (p : k[X]) :
    (truncatedPolyCubeToSq k).hom.left.hom (AdjoinRoot.mk ((X : k[X]) ^ 3) p) =
      AdjoinRoot.mk ((X : k[X]) ^ 2) p :=
  (DFunLike.congr_fun (homMk'_hom_left_hom (A := truncatedPoly k 3) (B := truncatedPoly k 2)
    (AdjoinRoot.algHomOfDvd k ((X : k[X]) ^ 3) ((X : k[X]) ^ 2) (pow_dvd_pow X (by decide))) _)
    (AdjoinRoot.mk ((X : k[X]) ^ 3) p)).trans <|
    (AdjoinRoot.algHom_mk (AdjoinRoot.algHomOfDvd k ((X : k[X]) ^ 3) ((X : k[X]) ^ 2)
      (pow_dvd_pow X (by decide))) p).trans <| by
      rw [AdjoinRoot.algHomOfDvd_root, AdjoinRoot.aeval_eq]

/-- Surjectivity of the underlying $k$-algebra map of `truncatedPolyCubeToSq k`. -/
theorem truncatedPolyCubeToSq_surjective (k : Type u) [Field k] :
    Function.Surjective (truncatedPolyCubeToSq k).hom.left.hom := fun y ↦
  let ⟨p, hp⟩ := AdjoinRoot.mk_surjective y
  ⟨AdjoinRoot.mk ((X : k[X]) ^ 3) p, (truncatedPolyCubeToSq_mk p).trans hp⟩

/-- The canonical surjection $k[t]/(t^3) \twoheadrightarrow k[t]/(t^2)$ (`truncatedPolyCubeToSq k`)
is a small extension in `ArtinLocalAlg k k` with kernel spanned by $t^2 \ne 0$. -/
theorem isSmallExtension_truncatedPolyCubeToSq (k : Type u) [Field k] :
    IsSmallExtension (truncatedPolyCubeToSq k) := by
  let R3 := AdjoinRoot ((X : k[X]) ^ 3)
  let t2 : (truncatedPoly k 3).obj.left := AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2)
  have ht2_eq : (t2 : R3) = AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2 := by
    change AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2) = _
    rw [map_pow, AdjoinRoot.mk_X]
    rfl
  refine (isSmallExtension_iff (truncatedPolyCubeToSq k)).mpr
    ⟨truncatedPolyCubeToSq_surjective k, t2, ht2_eq ▸ adjoinRoot_X_cube_root_sq_ne_zero k, ?_,
      fun x hx ↦ ht2_eq ▸ adjoinRoot_X_cube_aug_zero_mul_root_sq
        (m := x) (augmentation_eq_zero_iff.mpr hx)⟩
  ext y
  obtain ⟨p, hy⟩ : ∃ p : k[X], AdjoinRoot.mk ((X : k[X]) ^ 3) p = (y : R3) :=
    AdjoinRoot.mk_surjective (y : R3)
  have hker_iff : y ∈ RingHom.ker (truncatedPolyCubeToSq k).hom.left.hom ↔ X ^ 2 ∣ p := by
    change (truncatedPolyCubeToSq k).hom.left.hom y = 0 ↔ X ^ 2 ∣ p
    rw [← hy, truncatedPolyCubeToSq_mk]
    exact AdjoinRoot.mk_eq_zero
  have hspan_iff : y ∈ Ideal.span {t2} ↔ X ^ 2 ∣ p := by
    rw [Ideal.mem_span_singleton]
    refine ⟨?_, fun ⟨q, hq⟩ ↦
      ⟨(AdjoinRoot.mk ((X : k[X]) ^ 3) q : (truncatedPoly k 3).obj.left), ?_⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨q, hq⟩ : ∃ q : k[X], AdjoinRoot.mk ((X : k[X]) ^ 3) q = (z : R3) :=
        AdjoinRoot.mk_surjective (z : R3)
      have hz' : AdjoinRoot.mk ((X : k[X]) ^ 3) p =
          AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2 * q) := by
        rw [map_mul]
        exact hy.trans (hz.trans (congrArg _ hq.symm))
      obtain ⟨r, hr⟩ := AdjoinRoot.mk_eq_mk.mp hz'
      exact ⟨q + X * r, by rw [eq_add_of_sub_eq' hr]; ring⟩
    · have hmul_mk : AdjoinRoot.mk ((X : k[X]) ^ 3) p =
          AdjoinRoot.mk ((X : k[X]) ^ 3) (X ^ 2) * AdjoinRoot.mk ((X : k[X]) ^ 3) q := by
        rw [← map_mul, hq]
      exact hy.symm.trans hmul_mk
  exact hker_iff.trans hspan_iff.symm

/-! ### The small extension `truncatedPoly k 3 ⟶ dualNumbers k k` -/

/-- Canonical $k$-algebra surjection `AdjoinRoot (X ^ 3 : k[X]) →ₐ[k] k[ε]` sending the class of
`X` to `ε`. -/
noncomputable def adjoinRootCubeToDualNumbersAlgHom (k : Type u) [Field k] :
    AdjoinRoot ((X : k[X]) ^ 3) →ₐ[k] k[ε] :=
  AdjoinRoot.liftAlgHom ((X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
    (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])

/-- Evaluation of `adjoinRootCubeToDualNumbersAlgHom` on scalar elements `AdjoinRoot.of (X ^ 3) c`.
-/
@[simp, grind =] theorem adjoinRootCubeToDualNumbersAlgHom_of {k : Type u} [Field k] (c : k) :
    adjoinRootCubeToDualNumbersAlgHom k (AdjoinRoot.of ((X : k[X]) ^ 3) c) =
      TrivSqZeroExt.inl c := by
  rw [adjoinRootCubeToDualNumbersAlgHom, AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- Evaluation of `adjoinRootCubeToDualNumbersAlgHom` at the canonical generator
`AdjoinRoot.root (X ^ 3)`. -/
@[simp, grind =] theorem adjoinRootCubeToDualNumbersAlgHom_root (k : Type u) [Field k] :
    adjoinRootCubeToDualNumbersAlgHom k (AdjoinRoot.root ((X : k[X]) ^ 3)) = DualNumber.eps :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `adjoinRootCubeToDualNumbersAlgHom` vanishes on the square of the canonical generator. -/
theorem adjoinRootCubeToDualNumbersAlgHom_root_sq (k : Type u) [Field k] :
    adjoinRootCubeToDualNumbersAlgHom k (AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2) = 0 := by
  rw [map_pow, adjoinRootCubeToDualNumbersAlgHom_root, pow_two, DualNumber.eps_mul_eps]

/-- An element of `AdjoinRoot ((X : k[X]) ^ 3)` lies in the kernel of
`adjoinRootCubeToDualNumbersAlgHom k` if and only if it is a scalar multiple of $t^2$. -/
theorem adjoinRootCubeToDualNumbersAlgHom_eq_zero_iff {k : Type u} [Field k]
    {x : AdjoinRoot ((X : k[X]) ^ 3)} :
    adjoinRootCubeToDualNumbersAlgHom k x = 0 ↔
      ∃ c : k, x = AdjoinRoot.of _ c * AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ by simp [hc, adjoinRootCubeToDualNumbersAlgHom_root_sq]⟩
  obtain ⟨a, b, c, rfl⟩ := adjoinRoot_X_cube_decompose x
  have heval : TrivSqZeroExt.inl a + TrivSqZeroExt.inl b * DualNumber.eps = 0 := by
    simpa [adjoinRootCubeToDualNumbersAlgHom_root_sq] using h
  exact ⟨c, by simp [show a = 0 by simpa using congrArg TrivSqZeroExt.fst heval,
    show b = 0 by simpa using congrArg TrivSqZeroExt.snd heval]⟩

/-- The kernel of `adjoinRootCubeToDualNumbersAlgHom k` is the principal ideal spanned by $t^2$. -/
theorem ker_adjoinRootCubeToDualNumbersAlgHom (k : Type u) [Field k] :
    RingHom.ker (adjoinRootCubeToDualNumbersAlgHom k).toRingHom =
      Ideal.span {AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2} := by
  ext x
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_span_singleton']
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ by simp [← hy, adjoinRootCubeToDualNumbersAlgHom_root_sq]⟩
  obtain ⟨c, hc⟩ := adjoinRootCubeToDualNumbersAlgHom_eq_zero_iff.mp hx
  exact ⟨AdjoinRoot.of _ c, hc.symm⟩

/-- Any element $x \in k[t]/(t^3)$ annihilated by $t$ maps to $0$ in $k[\varepsilon]$ under
`adjoinRootCubeToDualNumbersAlgHom k`. -/
theorem adjoinRootCubeToDualNumbersAlgHom_eq_zero_of_root_mul_eq_zero {k : Type u} [Field k]
    {x : AdjoinRoot ((X : k[X]) ^ 3)}
    (hx : AdjoinRoot.root ((X : k[X]) ^ 3) * x = 0) :
    adjoinRootCubeToDualNumbersAlgHom k x = 0 := by
  have hmem : x ∈ Ideal.span {AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2} :=
    Ideal.mem_span_singleton.mpr <|
      (AdjoinRoot.root_X_pow_pow_mul_eq_zero_iff (n := 3) (i := 1) x).mp (by simpa using hx)
  simpa [← ker_adjoinRootCubeToDualNumbersAlgHom k] using hmem

/-- Canonical surjective morphism $k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$ in
`ArtinLocalAlg k k` sending the class of $t$ to $\varepsilon$. -/
noncomputable def truncatedPolyCubeToDualNumbers (k : Type u) [Field k] :
    truncatedPoly k 3 ⟶ dualNumbers k k :=
  homMk' (A := truncatedPoly k 3) (B := dualNumbers k k) (adjoinRootCubeToDualNumbersAlgHom k)
    (AdjoinRoot.algHom_ext <| by
      change (dualNumbers k k).augmentation
          (adjoinRootCubeToDualNumbersAlgHom k (AdjoinRoot.root ((X : k[X]) ^ 3))) =
        (truncatedPoly k 3).augmentation (AdjoinRoot.root ((X : k[X]) ^ 3))
      rw [adjoinRootCubeToDualNumbersAlgHom_root, truncatedPoly_augmentation_root]
      exact (DFunLike.congr_fun (augmentation_dualNumbers (Λ := k) (k := k)) DualNumber.eps).trans
        DualNumber.fst_eps)

/-- Characterization of the underlying $k$-algebra map of `truncatedPolyCubeToDualNumbers`. -/
theorem truncatedPolyCubeToDualNumbers_def (k : Type u) [Field k] :
    (truncatedPolyCubeToDualNumbers k).hom.left.hom = adjoinRootCubeToDualNumbersAlgHom k :=
  homMk'_hom_left_hom (A := truncatedPoly k 3) (B := dualNumbers k k) _ _

/-- Pointwise evaluation of `truncatedPolyCubeToDualNumbers` via
`adjoinRootCubeToDualNumbersAlgHom`. -/
@[simp, grind =] theorem truncatedPolyCubeToDualNumbers_apply {k : Type u} [Field k]
    (x : (truncatedPoly k 3).obj.left) :
    (truncatedPolyCubeToDualNumbers k).hom.left.hom x =
      adjoinRootCubeToDualNumbersAlgHom k x :=
  DFunLike.congr_fun (truncatedPolyCubeToDualNumbers_def k) x

/-- Surjectivity of the underlying $k$-algebra map of `truncatedPolyCubeToDualNumbers k`. -/
theorem truncatedPolyCubeToDualNumbers_surjective (k : Type u) [Field k] :
    Function.Surjective (truncatedPolyCubeToDualNumbers k).hom.left.hom := fun z ↦ by
  let z' : k[ε] := z
  let x₀ : (truncatedPoly k 3).obj.left :=
    AdjoinRoot.of _ z'.fst + AdjoinRoot.of _ z'.snd * AdjoinRoot.root ((X : k[X]) ^ 3)
  refine ⟨x₀, (truncatedPolyCubeToDualNumbers_apply x₀).trans ?_⟩
  change adjoinRootCubeToDualNumbersAlgHom k
    (AdjoinRoot.of _ z'.fst + AdjoinRoot.of _ z'.snd * AdjoinRoot.root ((X : k[X]) ^ 3)) = z'
  rw [map_add, map_mul, adjoinRootCubeToDualNumbersAlgHom_of,
    adjoinRootCubeToDualNumbersAlgHom_of, adjoinRootCubeToDualNumbersAlgHom_root]
  ext <;> simp

/-- The canonical surjection $k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$
(`truncatedPolyCubeToDualNumbers k`) is a small extension in `ArtinLocalAlg k k` with kernel
spanned by $t^2 \ne 0$. -/
theorem isSmallExtension_truncatedPolyCubeToDualNumbers (k : Type u) [Field k] :
    IsSmallExtension (truncatedPolyCubeToDualNumbers k) := by
  let t2 : (truncatedPoly k 3).obj.left := AdjoinRoot.root ((X : k[X]) ^ 3) ^ 2
  refine (isSmallExtension_iff (truncatedPolyCubeToDualNumbers k)).mpr
    ⟨truncatedPolyCubeToDualNumbers_surjective k, t2, adjoinRoot_X_cube_root_sq_ne_zero k, ?_,
      fun x hx ↦ adjoinRoot_X_cube_aug_zero_mul_root_sq (m := x)
        (augmentation_eq_zero_iff.mpr hx)⟩
  change RingHom.ker (truncatedPolyCubeToDualNumbers k).hom.left.hom.toRingHom = _
  rw [truncatedPolyCubeToDualNumbers_def]
  exact ker_adjoinRootCubeToDualNumbersAlgHom k

end TauCeti.Deformation.ArtinLocalAlg
