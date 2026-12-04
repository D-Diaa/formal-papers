module

public import PaperLib.FieldTheory.DifferentialGalois.DifferentialClosure.Algebraic
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
import PaperLib.FieldTheory.DifferentialGalois.DifferentialClosure.OneStepBlum
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Existence of Differentially Closed Extensions in Characteristic Zero

This module proves the constructive existence of differentially closed extensions (and
differentially algebraic, constant-preserving differentially closed extensions) for differential
fields in characteristic zero:

1. **One-step generic Blum extension** (`PaperLib.Derivation.exists_oneStep_blum_extension`): given
   a characteristic-zero differential field `(K, D)` and an irreducible Blum pair `(P, Q)` of order
   `n` over `K`, constructs a differential field extension `(L, D_L)` in the same universe via
   localization away from `S_P * Q`, quotienting by the differential ideal `(P)` and a maximal
   differential ideal, and passing to the fraction field, such that `(P, Q)` has a root in `L` and
   no new constants are introduced whenever `D.constantSubfield` is algebraically closed.
2. **Transfinite Blum step** (`PaperLib.Derivation.exists_transfinite_blum_step`): via a maximal
   partial chain (`zorn_le_nonempty`) and directed colimits (`DirectLimit`) over all Blum pairs over
   `(K, D)`, constructs a single differential field extension `(K₁, D₁)` solving every Blum pair
   over `K` and introducing no new constants whenever `D.constantSubfield` is algebraically closed.
3. **Countable $\omega$-colimit and differentially algebraic differentially closed extensions**
   (`PaperLib.Derivation.exists_isDifferentiallyClosed_extension`,
   `PaperLib.Derivation.exists_diffAlgebraic_isDifferentiallyClosed_extension`,
   `PaperLib.RatFunc.exists_diffAlgebraic_isDifferentiallyClosed_extension`): iterating the
   transfinite Blum step over `ℕ` and taking the directed colimit yields a differentially closed
   extension `(M, D_M)` (preserving constants whenever `D_F.constantSubfield` is algebraically
   closed), whose differentially algebraic subfield
   `PaperLib.Derivation.diffAlgebraicSubfield F D_M h_ext` is differentially closed and
   differentially algebraic over `(F, D_F)`.

## Main declarations

- `PaperLib.Derivation.exists_transfinite_blum_step`: transfinite extension solving all Blum pairs
  over `(K, D)`.
- `PaperLib.Derivation.exists_isDifferentiallyClosed_extension`: differentially closed extension of
  any characteristic-zero differential field (preserving constants when `D.constantSubfield` is
  algebraically closed).
- `PaperLib.Derivation.exists_diffAlgebraic_isDifferentiallyClosed_extension`: existence of a
  differentially algebraic, differentially closed extension `(K, D_K)` for any characteristic-zero
  differential field `(F, D_F)` (preserving constants when `D_F.constantSubfield` is algebraically
  closed).
- `PaperLib.RatFunc.exists_diffAlgebraic_isDifferentiallyClosed_extension`: differentially
  algebraic, differentially closed extension with no new constants of the rational function field
  `(RatFunc C, RatFunc.derivation C)` over any algebraically closed field `C` of characteristic
  zero.
-/

public section

universe u

open scoped Polynomial nonZeroDivisors

namespace PaperLib.Derivation

open _root_.Derivation

/-! ### Directed colimits of differential fields and transfinite Blum step -/

section DirectLimitAndTransfinite

private lemma hasNoNewConstants_refl {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) : HasNoNewConstants D D :=
  (hasNoNewConstants_iff).mpr fun c hc ↦ ⟨c, hc, rfl⟩

private noncomputable def directLimitDerivation {R ι : Type*} [CommRing R] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*} [∀ i, Field (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃i j⦄, i ≤ j → G i →ₐ[R] G j)
    [DirectedSystem G (fun i j h ↦ (f h : G i → G j))]
    (D : ∀ i, Derivation R (G i) (G i))
    (hD : ∀ ⦃i j⦄ (h : i ≤ j) (x : G i), D j (f h x) = f h (D i x)) :
    Derivation R (DirectLimit G fun _ _ h ↦ f h) (DirectLimit G fun _ _ h ↦ f h) :=
  let toFun : DirectLimit G (fun i j h ↦ f h) → DirectLimit G (fun i j h ↦ f h) :=
    DirectLimit.map f f (fun i ↦ (D i : G i → G i)) fun _ _ h x ↦ (hD h x).symm
  { toFun := toFun
    map_add' := fun x y ↦ DirectLimit.induction₂ f (fun i a b ↦ by
      change toFun (⟦⟨i, a⟩⟧ + ⟦⟨i, b⟩⟧) = toFun ⟦⟨i, a⟩⟧ + toFun ⟦⟨i, b⟩⟧
      dsimp only [toFun]
      rw [DirectLimit.add_def, DirectLimit.map_def, DirectLimit.map_def, DirectLimit.map_def,
        map_add, ← DirectLimit.add_def]) x y
    map_smul' := fun r x ↦ DirectLimit.induction f (fun i a ↦ by
      change toFun (r • ⟦⟨i, a⟩⟧) = r • toFun ⟦⟨i, a⟩⟧
      dsimp only [toFun]
      rw [DirectLimit.smul_def, DirectLimit.map_def, DirectLimit.map_def,
        _root_.Derivation.map_smul, ← DirectLimit.smul_def]) x
    map_one_eq_zero' := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      change toFun 1 = 0
      dsimp only [toFun]
      rw [DirectLimit.one_def i, DirectLimit.map_def, (D i).map_one_eq_zero, DirectLimit.zero_def i]
    leibniz' := fun x y ↦ DirectLimit.induction₂ f (fun i a b ↦ by
      let L := DirectLimit G fun _ _ h ↦ f h
      change toFun ((⟦⟨i, a⟩⟧ : L) * ⟦⟨i, b⟩⟧) =
        (⟦⟨i, a⟩⟧ : L) * toFun ⟦⟨i, b⟩⟧ + (⟦⟨i, b⟩⟧ : L) * toFun ⟦⟨i, a⟩⟧
      dsimp only [toFun]
      rw [DirectLimit.mul_def, DirectLimit.map_def, DirectLimit.map_def, DirectLimit.map_def]
      dsimp only
      rw [(D i).leibniz a b]
      change ⟦⟨i, a * (D i) b + b * (D i) a⟩⟧ =
        (⟦⟨i, a⟩⟧ : L) * ⟦⟨i, (D i) b⟩⟧ + (⟦⟨i, b⟩⟧ : L) * ⟦⟨i, (D i) a⟩⟧
      rw [DirectLimit.mul_def, DirectLimit.mul_def, DirectLimit.add_def]) x y }

private lemma directLimitDerivation_of {R ι : Type*} [CommRing R] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*} [∀ i, Field (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃i j⦄, i ≤ j → G i →ₐ[R] G j)
    [DirectedSystem G (fun i j h ↦ (f h : G i → G j))]
    (D : ∀ i, Derivation R (G i) (G i))
    (hD : ∀ ⦃i j⦄ (h : i ≤ j) (x : G i), D j (f h x) = f h (D i x)) (i : ι) (x : G i) :
    directLimitDerivation f D hD (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i x) =
      DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i (D i x) := by
  change DirectLimit.map f f (fun a ↦ (D a : G a → G a))
    (fun _ _ h y ↦ (hD h y).symm) ⟦⟨i, x⟩⟧ = ⟦⟨i, D i x⟩⟧
  rw [DirectLimit.map_def]

private lemma directLimit_hasNoNewConstants {R ι : Type*} [CommRing R] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*} [∀ i, Field (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃i j⦄, i ≤ j → G i →ₐ[R] G j)
    [DirectedSystem G (fun i j h ↦ (f h : G i → G j))]
    (D : ∀ i, Derivation R (G i) (G i))
    (hD : ∀ ⦃i j⦄ (h : i ≤ j) (x : G i), D j (f h x) = f h (D i x)) (i₀ : ι)
    (hnnc : ∀ j (h : i₀ ≤ j),
      ∀ c ∈ (D j).constantSubring, ∃ c₀ ∈ (D i₀).constantSubfield, f h c₀ = c) :
    ∀ c ∈ (directLimitDerivation f D hD).constantSubring,
      ∃ c₀ ∈ (D i₀).constantSubfield,
        DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀ c₀ = c := by
  let L := DirectLimit G fun _ _ h ↦ f h
  let D_L := directLimitDerivation f D hD
  let ι₀ : G i₀ →ₐ[R] L := DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀
  intro c hc
  rw [mem_constantSubring_iff] at hc
  induction c using DirectLimit.induction with
  | _ j x =>
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i₀ j
    have hof_eq : (⟦⟨j, x⟩⟧ : L) = DirectLimit.Algebra.of G (fun _ _ h ↦ f h) k (f hjk x) :=
      (DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h ↦ f h) (i := j) (j := k) hjk x).symm
    rw [hof_eq] at hc ⊢
    change D_L (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) k (f hjk x)) = 0 at hc
    rw [directLimitDerivation_of, ← map_zero (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) k)] at hc
    have hDk : f hjk x ∈ (D k).constantSubring :=
      mem_constantSubring_iff.mpr
        ((DirectLimit.Algebra.of G (fun _ _ h ↦ f h) k).toRingHom.injective hc)
    obtain ⟨c₀, hc₀, hfc₀⟩ := hnnc k hik (f hjk x) hDk
    refine ⟨c₀, hc₀, ?_⟩
    change ι₀ c₀ = DirectLimit.Algebra.of G (fun _ _ h ↦ f h) k (f hjk x)
    rw [← hfc₀]
    exact (DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h ↦ f h)
      (i := i₀) (j := k) hik c₀).symm

private lemma directLimit_exists_index_of_finset {R ι : Type*} [CommRing R] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*} [∀ i, Field (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃i j⦄, i ≤ j → G i →ₐ[R] G j)
    [DirectedSystem G (fun i j h ↦ (f h : G i → G j))]
    (s : Finset (DirectLimit G fun _ _ h ↦ f h)) :
    ∃ i : ι, ∀ x ∈ s, ∃ y : G i, DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i y = x := by
  classical
  let φ := DirectLimit.Algebra.of G (fun _ _ h ↦ f h)
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert x s _ ih =>
    obtain ⟨i₁, hi₁⟩ := ih
    have hex : ∃ i₂ y₂, φ i₂ y₂ = x := by
      induction x using DirectLimit.induction with | _ i₂ y₂ => exact ⟨i₂, y₂, rfl⟩
    obtain ⟨i₂, y₂, rfl⟩ := hex
    obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact ⟨f hk₂ y₂, DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h ↦ f h)
        (i := i₂) (j := k) hk₂ y₂⟩
    · obtain ⟨y₁, rfl⟩ := hi₁ z hzs
      exact ⟨f hk₁ y₁, DirectLimit.Algebra.of_f (G := G) (f := fun a b h ↦ f h)
        (i := i₁) (j := k) hk₁ y₁⟩

private lemma directLimit_exists_mvPolynomial_map {R ι : Type*} [CommRing R] [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*} [∀ i, Field (G i)] [∀ i, Algebra R (G i)]
    (f : ∀ ⦃_i _j⦄, _i ≤ _j → G _i →ₐ[R] G _j)
    [DirectedSystem G (fun i j h ↦ (f h : G i → G j))] (n : ℕ)
    (P Q : MvPolynomial (Fin (n + 1)) (DirectLimit G fun _i _j h ↦ f h)) :
    ∃ (i : ι) (P₀ Q₀ : MvPolynomial (Fin (n + 1)) (G i)),
      MvPolynomial.map (DirectLimit.Algebra.of G (fun _i _j h ↦ f h) i).toRingHom P₀ = P ∧
      MvPolynomial.map (DirectLimit.Algebra.of G (fun _i _j h ↦ f h) i).toRingHom Q₀ = Q := by
  classical
  let φ := DirectLimit.Algebra.of G (fun i j h ↦ f h)
  obtain ⟨i, hi⟩ := directLimit_exists_index_of_finset f (P.coeffs ∪ Q.coeffs)
  have liftPoly : ∀ F : MvPolynomial (Fin (n + 1)) (DirectLimit G fun i j h ↦ f h),
      (∀ c ∈ F.coeffs, c ∈ P.coeffs ∪ Q.coeffs) →
      ∃ F₀ : MvPolynomial (Fin (n + 1)) (G i), MvPolynomial.map (φ i).toRingHom F₀ = F :=
    fun F hF ↦ by
      let g : F.support → G i := fun s ↦
        (hi _ (hF _ (MvPolynomial.coeff_mem_coeffs s.1
          (MvPolynomial.mem_support_iff.mp s.2)))).choose
      refine ⟨∑ s ∈ F.support.attach, MvPolynomial.monomial s.1 (g s), ?_⟩
      have hg : ∀ s : F.support, (φ i).toRingHom (g s) = F.coeff s.1 := fun s ↦
        (hi _ (hF _ (MvPolynomial.coeff_mem_coeffs s.1
          (MvPolynomial.mem_support_iff.mp s.2)))).choose_spec
      simp only [map_sum, MvPolynomial.map_monomial, hg]
      rw [Finset.sum_attach F.support (fun s ↦ MvPolynomial.monomial s (F.coeff s))]
      exact F.as_sum.symm
  obtain ⟨P₀, hP₀⟩ := liftPoly P fun c hc ↦ Finset.mem_union_left _ hc
  obtain ⟨Q₀, hQ₀⟩ := liftPoly Q fun c hc ↦ Finset.mem_union_right _ hc
  exact ⟨i, P₀, Q₀, hP₀, hQ₀⟩

private lemma hasNoNewConstants_trans {R F E K : Type*} [CommRing R] [Field F] [Field E] [Field K]
    [Algebra R F] [Algebra R E] [Algebra R K] (φFE : F →ₐ[R] E) (φEK : E →ₐ[R] K)
    {D_F : Derivation R F F} {D_E : Derivation R E E} {D_K : Derivation R K K}
    (h1 : let _ : Algebra F E := φFE.toRingHom.toAlgebra; HasNoNewConstants D_F D_E)
    (h2 : let _ : Algebra E K := φEK.toRingHom.toAlgebra; HasNoNewConstants D_E D_K) :
    let _ : Algebra F K := (φEK.comp φFE).toRingHom.toAlgebra
    HasNoNewConstants D_F D_K := by
  let _ : Algebra F E := φFE.toRingHom.toAlgebra
  let _ : Algebra E K := φEK.toRingHom.toAlgebra
  let _ : Algebra F K := (φEK.comp φFE).toRingHom.toAlgebra
  rw [hasNoNewConstants_iff] at h1 h2 ⊢
  intro c hc
  obtain ⟨cE, hcE, rfl⟩ := h2 c hc
  obtain ⟨cF, hcF, rfl⟩ := h1 cE hcE
  exact ⟨cF, hcF, rfl⟩

private lemma isAlgClosed_constantSubfield_of_equiv {R F K : Type*} [CommRing R] [Field F]
    [Field K] [Algebra R F] [Algebra R K] (φ : F →ₐ[R] K)
    {D_F : Derivation R F F} {D_K : Derivation R K K}
    (h_ext : ∀ x : F, D_K (φ x) = φ (D_F x))
    (h_nnc : let _ : Algebra F K := φ.toRingHom.toAlgebra; HasNoNewConstants D_F D_K)
    [IsAlgClosed D_F.constantSubfield] :
    IsAlgClosed D_K.constantSubfield := by
  let _ : Algebra F K := φ.toRingHom.toAlgebra
  let ψ : D_F.constantSubfield →+* D_K.constantSubfield := constantRingHom h_ext
  have hbij : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ Subtype.ext (φ.injective (congrArg Subtype.val hxy)), fun c ↦ ?_⟩
    obtain ⟨c₀, hc₀, hceq⟩ := (hasNoNewConstants_iff).mp h_nnc (c : K) c.2
    exact ⟨⟨c₀, hc₀⟩, Subtype.ext hceq⟩
  let e := RingEquiv.ofBijective ψ hbij
  let e₀ : D_K.constantSubfield →+* D_F.constantSubfield := e.symm.toRingHom
  refine IsAlgClosed.of_exists_root D_K.constantSubfield fun p _ hp ↦ ?_
  have hdeg : (p.map e₀).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e₀) hdeg
  refine ⟨e r, e.symm.injective ?_⟩
  rw [map_zero]
  have hev : e₀ (p.eval (e r)) = (p.map e₀).eval (e.symm (e r)) := by
    change e₀ (p.eval₂ (RingHom.id _) (e r)) =
      (p.map e₀).eval₂ (RingHom.id _) (e₀ (e r))
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, RingHom.comp_id, RingHom.id_comp]
  change e₀ (p.eval (e r)) = 0
  rw [hev, e.symm_apply_apply]
  exact hr

private structure BlumPairData (K : Type u) [Field K] where
  order : ℕ
  P : MvPolynomial (Fin (order + 1)) K
  Q : MvPolynomial (Fin (order + 1)) K
  hP : Irreducible P
  hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last order) P).natDegree
  hQ : Q ≠ 0
  hdegQ : (MvPolynomial.finSuccEquiv' K (Fin.last order) Q).natDegree <
    (MvPolynomial.finSuccEquiv' K (Fin.last order) P).natDegree

private noncomputable instance instLinearOrderBlumPairData (K : Type u) [Field K] :
    LinearOrder (BlumPairData K) :=
  let _ : DecidableRel (WellOrderingRel : BlumPairData K → BlumPairData K → Prop) :=
    Classical.decRel _
  linearOrderOfSTO WellOrderingRel

private instance instWellFoundedLTBlumPairData (K : Type u) [Field K] :
    WellFoundedLT (BlumPairData K) :=
  ⟨fun a ↦ WellOrderingRel.isWellOrder.wf.apply a⟩

private abbrev BlumOrder (K : Type u) [Field K] := WithBot (WithTop (BlumPairData K))

private structure RawStage (R : Type*) [CommRing R] where
  carrier : Type u
  [fieldInst : Field carrier]
  [charZeroInst : CharZero carrier]
  [algInst : Algebra R carrier]
  deriv : Derivation R carrier carrier

attribute [instance] RawStage.fieldInst RawStage.charZeroInst RawStage.algInst

private structure TransfiniteNode (R : Type*) (K : Type u) [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) where
  carrier : Type u
  [fieldInst : Field carrier]
  [charZeroInst : CharZero carrier]
  [algRInst : Algebra R carrier]
  [algKInst : Algebra K carrier]
  [towerInst : IsScalarTower R K carrier]
  deriv : Derivation R carrier carrier
  extends_K : ∀ x : K, deriv (algebraMap K carrier x) = algebraMap K carrier (D x)
  no_new_const : IsAlgClosed D.constantSubfield → HasNoNewConstants D deriv

attribute [instance] TransfiniteNode.fieldInst TransfiniteNode.charZeroInst
  TransfiniteNode.algRInst TransfiniteNode.algKInst TransfiniteNode.towerInst

private def transfiniteNodeCastAlgHom {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {N₁ N₂ : TransfiniteNode.{u} R K D} (h : N₁ = N₂) :
    N₁.carrier →ₐ[K] N₂.carrier := by
  subst h
  exact AlgHom.id K N₁.carrier

private lemma transfiniteNodeCastAlgHom_heq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {N₁ N₂ : TransfiniteNode.{u} R K D} (h : N₁ = N₂)
    (x : N₁.carrier) :
    HEq (transfiniteNodeCastAlgHom h x) x := by
  subst h
  rfl

private lemma transfiniteNode_algHom_heq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A₁ A₂ B₁ B₂ : TransfiniteNode.{u} R K D}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f₁ : A₁.carrier →ₐ[K] B₁.carrier) (f₂ : A₂.carrier →ₐ[K] B₂.carrier)
    (happly : ∀ (x₁ : A₁.carrier) (x₂ : A₂.carrier), HEq x₁ x₂ → HEq (f₁ x₁) (f₂ x₂)) :
    HEq f₁ f₂ := by
  subst hA hB
  exact heq_of_eq (AlgHom.ext fun x ↦ eq_of_heq (happly x x HEq.rfl))

private lemma transfiniteNode_apply_heq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A₁ A₂ B₁ B₂ : TransfiniteNode.{u} R K D}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : A₁.carrier →ₐ[K] B₁.carrier} {f₂ : A₂.carrier →ₐ[K] B₂.carrier}
    (hf : HEq f₁ f₂) {x₁ : A₁.carrier} {x₂ : A₂.carrier} (hx : HEq x₁ x₂) :
    HEq (f₁ x₁) (f₂ x₂) := by
  subst hA hB hf hx
  rfl

private structure PartialBlumChain (R : Type*) (K : Type u) [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) where
  dom : Set (BlumOrder K)
  lower : IsLowerSet dom
  node : ∀ α : BlumOrder K, α ∈ dom → TransfiniteNode.{u} R K D
  hom : ∀ {α β : BlumOrder K} (hα : α ∈ dom) (hβ : β ∈ dom), α ≤ β →
    (node α hα).carrier →ₐ[K] (node β hβ).carrier
  hom_id : ∀ {α} (hα : α ∈ dom) x, hom hα hα le_rfl x = x
  hom_comp : ∀ {α β γ} (hα : α ∈ dom) (hβ : β ∈ dom) (hγ : γ ∈ dom)
    (h1 : α ≤ β) (h2 : β ≤ γ) x,
    hom hβ hγ h2 (hom hα hβ h1 x) = hom hα hγ (h1.trans h2) x
  hom_deriv : ∀ {α β} (hα : α ∈ dom) (hβ : β ∈ dom) (h : α ≤ β) x,
    (node β hβ).deriv (hom hα hβ h x) = hom hα hβ h ((node α hα).deriv x)
  solved : ∀ (b : BlumPairData K) (hb : (↑(b : WithTop (BlumPairData K)) : BlumOrder K) ∈ dom),
    ∃ a : (node _ hb).carrier,
      evalDiffPoly (node _ hb).deriv
        (MvPolynomial.map (algebraMap K (node _ hb).carrier) b.P) a = 0 ∧
      evalDiffPoly (node _ hb).deriv
        (MvPolynomial.map (algebraMap K (node _ hb).carrier) b.Q) a ≠ 0

private structure PartialBlumChainLe {R : Type*} {K : Type u} [CommRing R] [Field K] [Algebra R K]
    {D : Derivation R K K} (P₁ P₂ : PartialBlumChain.{u} R K D) : Prop where
  dom_sub : P₁.dom ⊆ P₂.dom
  node_eq : ∀ {α} (hα : α ∈ P₁.dom), P₁.node α hα = P₂.node α (dom_sub hα)
  hom_eq : ∀ {α β} (hα : α ∈ P₁.dom) (hβ : β ∈ P₁.dom) (h : α ≤ β),
    HEq (P₁.hom hα hβ h) (P₂.hom (dom_sub hα) (dom_sub hβ) h)

private instance instPreorderPartialBlumChain {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) : Preorder (PartialBlumChain.{u} R K D) where
  le := PartialBlumChainLe
  le_refl _ := ⟨fun _ h ↦ h, fun _ ↦ rfl, fun _ _ _ ↦ HEq.rfl⟩
  le_trans _ _ _ h12 h23 :=
    ⟨fun _ h ↦ h23.dom_sub (h12.dom_sub h),
      fun hα ↦ (h12.node_eq hα).trans (h23.node_eq (h12.dom_sub hα)),
      fun hα hβ h ↦ (h12.hom_eq hα hβ h).trans (h23.hom_eq (h12.dom_sub hα) (h12.dom_sub hβ) h)⟩

private lemma transfiniteNodeCastAlgHom_left_comp_heq {R : Type*} {K : Type u} [CommRing R]
    [Field K] [Algebra R K] {D : Derivation R K K} {A B C : TransfiniteNode.{u} R K D}
    (h : B = C) (f : A.carrier →ₐ[K] B.carrier) :
    HEq ((transfiniteNodeCastAlgHom h).comp f) f := by
  subst h
  rfl

private lemma transfiniteNodeCastAlgHom_right_comp_heq {R : Type*} {K : Type u} [CommRing R]
    [Field K] [Algebra R K] {D : Derivation R K K} {A B C : TransfiniteNode.{u} R K D}
    (h : A = B) (f : B.carrier →ₐ[K] C.carrier) :
    HEq (f.comp (transfiniteNodeCastAlgHom h)) f := by
  subst h
  rfl

private lemma transfiniteNode_self_eq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A B : TransfiniteNode.{u} R K D}
    (h : A = B) {f : A.carrier →ₐ[K] A.carrier} {g : B.carrier →ₐ[K] B.carrier}
    (hf : HEq f g) (hg : ∀ z : B.carrier, g z = z) (x : A.carrier) :
    f x = x := by
  subst h hf
  exact hg x

private lemma transfiniteNode_comp_eq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A₁ A₂ B₁ B₂ C₁ C₂ : TransfiniteNode.{u} R K D}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
    {f₁ : A₁.carrier →ₐ[K] B₁.carrier} {f₂ : A₂.carrier →ₐ[K] B₂.carrier}
    {g₁ : B₁.carrier →ₐ[K] C₁.carrier} {g₂ : B₂.carrier →ₐ[K] C₂.carrier}
    {k₁ : A₁.carrier →ₐ[K] C₁.carrier} {k₂ : A₂.carrier →ₐ[K] C₂.carrier}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂)
    (hcomp : ∀ z : A₂.carrier, g₂ (f₂ z) = k₂ z) (x : A₁.carrier) :
    g₁ (f₁ x) = k₁ x := by
  subst hA hB hC hf hg hk
  exact hcomp x

private lemma transfiniteNode_deriv_cast {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A₁ A₂ B₁ B₂ : TransfiniteNode.{u} R K D}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {f₁ : A₁.carrier →ₐ[K] B₁.carrier} {f₂ : A₂.carrier →ₐ[K] B₂.carrier}
    (hf : HEq f₁ f₂) (hderiv : ∀ x : A₁.carrier, B₁.deriv (f₁ x) = f₁ (A₁.deriv x))
    (x : A₂.carrier) :
    B₂.deriv (f₂ x) = f₂ (A₂.deriv x) := by
  subst hA hB hf
  exact hderiv x

private lemma transfiniteNode_solved_cast {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {N₁ N₂ : TransfiniteNode.{u} R K D} (h : N₁ = N₂)
    (b : BlumPairData K) (a : N₁.carrier)
    (hP : evalDiffPoly N₁.deriv (MvPolynomial.map (algebraMap K N₁.carrier) b.P) a = 0)
    (hQ : evalDiffPoly N₁.deriv (MvPolynomial.map (algebraMap K N₁.carrier) b.Q) a ≠ 0) :
    ∃ a' : N₂.carrier,
      evalDiffPoly N₂.deriv (MvPolynomial.map (algebraMap K N₂.carrier) b.P) a' = 0 ∧
      evalDiffPoly N₂.deriv (MvPolynomial.map (algebraMap K N₂.carrier) b.Q) a' ≠ 0 := by
  subst h
  exact ⟨a, hP, hQ⟩

private noncomputable def chainUpperBoundDom {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D)) :
    Set (BlumOrder K) :=
  ⋃ P ∈ 𝒞, P.dom

private noncomputable def chainUpperBoundPick {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    {α : BlumOrder K} (hα : α ∈ chainUpperBoundDom 𝒞) : PartialBlumChain.{u} R K D := by
  classical
  exact (Set.mem_iUnion₂.mp hα).choose

private lemma chainUpperBoundPick_mem {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    {α : BlumOrder K} (hα : α ∈ chainUpperBoundDom 𝒞) :
    chainUpperBoundPick 𝒞 hα ∈ 𝒞 := by
  classical
  exact (Set.mem_iUnion₂.mp hα).choose_spec.1

private lemma chainUpperBoundPick_dom {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    {α : BlumOrder K} (hα : α ∈ chainUpperBoundDom 𝒞) :
    α ∈ (chainUpperBoundPick 𝒞 hα).dom := by
  classical
  exact (Set.mem_iUnion₂.mp hα).choose_spec.2

private noncomputable def chainUpperBoundNode {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    (α : BlumOrder K) (hα : α ∈ chainUpperBoundDom 𝒞) : TransfiniteNode.{u} R K D :=
  (chainUpperBoundPick 𝒞 hα).node α (chainUpperBoundPick_dom 𝒞 hα)

private lemma chainUpperBoundAgree {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {𝒞 : Set (PartialBlumChain.{u} R K D)}
    (h𝒞 : IsChain (· ≤ ·) 𝒞) {P₁ P₂ : PartialBlumChain.{u} R K D}
    (h₁ : P₁ ∈ 𝒞) (h₂ : P₂ ∈ 𝒞) {α : BlumOrder K}
    (ha₁ : α ∈ P₁.dom) (ha₂ : α ∈ P₂.dom) :
    P₁.node α ha₁ = P₂.node α ha₂ :=
  match h𝒞.total h₁ h₂ with
  | Or.inl h => h.node_eq ha₁
  | Or.inr h => (h.node_eq ha₂).symm

private noncomputable def chainUpperBoundHom {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    (h𝒞 : IsChain (· ≤ ·) 𝒞) {α β : BlumOrder K}
    (hα : α ∈ chainUpperBoundDom 𝒞) (hβ : β ∈ chainUpperBoundDom 𝒞) (h : α ≤ β) :
    (chainUpperBoundNode 𝒞 α hα).carrier →ₐ[K] (chainUpperBoundNode 𝒞 β hβ).carrier := by
  classical
  exact if hle : chainUpperBoundPick 𝒞 hα ≤ chainUpperBoundPick 𝒞 hβ then
    ((chainUpperBoundPick 𝒞 hβ).hom
      (hle.dom_sub (chainUpperBoundPick_dom 𝒞 hα)) (chainUpperBoundPick_dom 𝒞 hβ) h).comp
      (transfiniteNodeCastAlgHom (hle.node_eq (chainUpperBoundPick_dom 𝒞 hα)))
  else
    have hge : chainUpperBoundPick 𝒞 hβ ≤ chainUpperBoundPick 𝒞 hα :=
      (h𝒞.total (chainUpperBoundPick_mem 𝒞 hα) (chainUpperBoundPick_mem 𝒞 hβ)).resolve_left hle
    (transfiniteNodeCastAlgHom (hge.node_eq (chainUpperBoundPick_dom 𝒞 hβ)).symm).comp
      ((chainUpperBoundPick 𝒞 hα).hom
        (chainUpperBoundPick_dom 𝒞 hα) (hge.dom_sub (chainUpperBoundPick_dom 𝒞 hβ)) h)

private lemma chainUpperBoundHom_heq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} (𝒞 : Set (PartialBlumChain.{u} R K D))
    (h𝒞 : IsChain (· ≤ ·) 𝒞) {P : PartialBlumChain.{u} R K D} (hP : P ∈ 𝒞)
    {α β : BlumOrder K} (hα : α ∈ chainUpperBoundDom 𝒞) (hβ : β ∈ chainUpperBoundDom 𝒞)
    (hαP : α ∈ P.dom) (hβP : β ∈ P.dom) (h : α ≤ β) :
    HEq (chainUpperBoundHom 𝒞 h𝒞 hα hβ h) (P.hom hαP hβP h) := by
  by_cases hle : chainUpperBoundPick 𝒞 hα ≤ chainUpperBoundPick 𝒞 hβ
  · have hhom_eq : chainUpperBoundHom 𝒞 h𝒞 hα hβ h =
        ((chainUpperBoundPick 𝒞 hβ).hom
          (hle.dom_sub (chainUpperBoundPick_dom 𝒞 hα)) (chainUpperBoundPick_dom 𝒞 hβ) h).comp
          (transfiniteNodeCastAlgHom (hle.node_eq (chainUpperBoundPick_dom 𝒞 hα))) := by
      dsimp [chainUpperBoundHom]
      exact dite_eq_left hle
    rw [hhom_eq]
    refine transfiniteNode_algHom_heq
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hα) hP
        (chainUpperBoundPick_dom 𝒞 hα) hαP)
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hβ) hP
        (chainUpperBoundPick_dom 𝒞 hβ) hβP) _ _ fun x y hxy ↦ ?_
    simp only [AlgHom.comp_apply]
    have hx' : HEq (transfiniteNodeCastAlgHom (hle.node_eq (chainUpperBoundPick_dom 𝒞 hα)) x) y :=
      (transfiniteNodeCastAlgHom_heq _ x).trans hxy
    rcases h𝒞.total hP (chainUpperBoundPick_mem 𝒞 hβ) with hPb | hbP
    · exact transfiniteNode_apply_heq
        (hPb.node_eq hαP).symm (hPb.node_eq hβP).symm (hPb.hom_eq hαP hβP h).symm hx'
    · exact transfiniteNode_apply_heq
        (hbP.node_eq (hle.dom_sub (chainUpperBoundPick_dom 𝒞 hα)))
        (hbP.node_eq (chainUpperBoundPick_dom 𝒞 hβ))
        (hbP.hom_eq (hle.dom_sub (chainUpperBoundPick_dom 𝒞 hα))
          (chainUpperBoundPick_dom 𝒞 hβ) h) hx'
  · have hge : chainUpperBoundPick 𝒞 hβ ≤ chainUpperBoundPick 𝒞 hα :=
      (h𝒞.total (chainUpperBoundPick_mem 𝒞 hα) (chainUpperBoundPick_mem 𝒞 hβ)).resolve_left hle
    have hhom_eq : chainUpperBoundHom 𝒞 h𝒞 hα hβ h =
        (transfiniteNodeCastAlgHom (hge.node_eq (chainUpperBoundPick_dom 𝒞 hβ)).symm).comp
          ((chainUpperBoundPick 𝒞 hα).hom
            (chainUpperBoundPick_dom 𝒞 hα) (hge.dom_sub (chainUpperBoundPick_dom 𝒞 hβ)) h) := by
      dsimp [chainUpperBoundHom]
      exact dite_eq_right hle
    rw [hhom_eq]
    refine transfiniteNode_algHom_heq
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hα) hP
        (chainUpperBoundPick_dom 𝒞 hα) hαP)
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hβ) hP
        (chainUpperBoundPick_dom 𝒞 hβ) hβP) _ _ fun x y hxy ↦ ?_
    simp only [AlgHom.comp_apply]
    refine (transfiniteNodeCastAlgHom_heq _ _).trans ?_
    rcases h𝒞.total hP (chainUpperBoundPick_mem 𝒞 hα) with hPa | haP
    · exact transfiniteNode_apply_heq
        (hPa.node_eq hαP).symm (hPa.node_eq hβP).symm (hPa.hom_eq hαP hβP h).symm hxy
    · exact transfiniteNode_apply_heq
        (haP.node_eq (chainUpperBoundPick_dom 𝒞 hα))
        (haP.node_eq (hge.dom_sub (chainUpperBoundPick_dom 𝒞 hβ)))
        (haP.hom_eq (chainUpperBoundPick_dom 𝒞 hα)
          (hge.dom_sub (chainUpperBoundPick_dom 𝒞 hβ)) h) hxy

private noncomputable def chainUpperBound {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) (𝒞 : Set (PartialBlumChain.{u} R K D))
    (h𝒞 : IsChain (· ≤ ·) 𝒞) : PartialBlumChain.{u} R K D where
  dom := chainUpperBoundDom 𝒞
  lower := by
    intro α β hβα hα
    obtain ⟨P, hP, hαP⟩ := Set.mem_iUnion₂.mp hα
    exact Set.mem_iUnion₂.mpr ⟨P, hP, P.lower hβα hαP⟩
  node := chainUpperBoundNode 𝒞
  hom := chainUpperBoundHom 𝒞 h𝒞
  hom_id := fun {α} hα x ↦
    transfiniteNode_self_eq (by rfl)
      (chainUpperBoundHom_heq 𝒞 h𝒞 (chainUpperBoundPick_mem 𝒞 hα) hα hα
        (chainUpperBoundPick_dom 𝒞 hα) (chainUpperBoundPick_dom 𝒞 hα) le_rfl)
      ((chainUpperBoundPick 𝒞 hα).hom_id (chainUpperBoundPick_dom 𝒞 hα)) x
  hom_comp := fun {α β γ} hα hβ hγ h1 h2 x ↦ by
    obtain ⟨P₁, hP₁, ha₁⟩ := Set.mem_iUnion₂.mp hα
    obtain ⟨P₂, hP₂, hb₂⟩ := Set.mem_iUnion₂.mp hβ
    obtain ⟨P₃, hP₃, hc₃⟩ := Set.mem_iUnion₂.mp hγ
    have hex : ∃ P ∈ 𝒞, α ∈ P.dom ∧ β ∈ P.dom ∧ γ ∈ P.dom := by
      rcases h𝒞.total hP₁ hP₂ with h12 | h21 <;> rcases h𝒞.total hP₂ hP₃ with h23 | h32
      · exact ⟨P₃, hP₃, h23.dom_sub (h12.dom_sub ha₁), h23.dom_sub hb₂, hc₃⟩
      · exact ⟨P₂, hP₂, h12.dom_sub ha₁, hb₂, h32.dom_sub hc₃⟩
      · rcases h𝒞.total hP₁ hP₃ with h13 | h31
        · exact ⟨P₃, hP₃, h13.dom_sub ha₁, h23.dom_sub hb₂, hc₃⟩
        · exact ⟨P₁, hP₁, ha₁, h21.dom_sub hb₂, h31.dom_sub hc₃⟩
      · exact ⟨P₁, hP₁, ha₁, h21.dom_sub hb₂, h21.dom_sub (h32.dom_sub hc₃)⟩
    obtain ⟨P, hP, haP, hbP, hcP⟩ := hex
    exact transfiniteNode_comp_eq
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hα) hP
        (chainUpperBoundPick_dom 𝒞 hα) haP)
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hβ) hP
        (chainUpperBoundPick_dom 𝒞 hβ) hbP)
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hγ) hP
        (chainUpperBoundPick_dom 𝒞 hγ) hcP)
      (chainUpperBoundHom_heq 𝒞 h𝒞 hP hα hβ haP hbP h1)
      (chainUpperBoundHom_heq 𝒞 h𝒞 hP hβ hγ hbP hcP h2)
      (chainUpperBoundHom_heq 𝒞 h𝒞 hP hα hγ haP hcP (h1.trans h2))
      (P.hom_comp haP hbP hcP h1 h2) x
  hom_deriv := fun {α β} hα hβ h x ↦ by
    obtain ⟨P₁, hP₁, ha₁⟩ := Set.mem_iUnion₂.mp hα
    obtain ⟨P₂, hP₂, hb₂⟩ := Set.mem_iUnion₂.mp hβ
    have hex : ∃ P ∈ 𝒞, α ∈ P.dom ∧ β ∈ P.dom := by
      rcases h𝒞.total hP₁ hP₂ with h12 | h21
      · exact ⟨P₂, hP₂, h12.dom_sub ha₁, hb₂⟩
      · exact ⟨P₁, hP₁, ha₁, h21.dom_sub hb₂⟩
    obtain ⟨P, hP, haP, hbP⟩ := hex
    exact transfiniteNode_deriv_cast
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hα) hP
        (chainUpperBoundPick_dom 𝒞 hα) haP).symm
      (chainUpperBoundAgree h𝒞 (chainUpperBoundPick_mem 𝒞 hβ) hP
        (chainUpperBoundPick_dom 𝒞 hβ) hbP).symm
      (chainUpperBoundHom_heq 𝒞 h𝒞 hP hα hβ haP hbP h).symm
      (P.hom_deriv haP hbP h) x
  solved := fun b hb ↦ (chainUpperBoundPick 𝒞 hb).solved b (chainUpperBoundPick_dom 𝒞 hb)

private lemma le_chainUpperBound {R : Type*} {K : Type u} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) (𝒞 : Set (PartialBlumChain.{u} R K D)) (h𝒞 : IsChain (· ≤ ·) 𝒞)
    {P : PartialBlumChain.{u} R K D} (hP : P ∈ 𝒞) : P ≤ chainUpperBound D 𝒞 h𝒞 :=
  have hsub : P.dom ⊆ (chainUpperBound D 𝒞 h𝒞).dom := fun _ hα ↦ Set.mem_iUnion₂.mpr ⟨P, hP, hα⟩
  ⟨hsub,
    fun hα ↦ chainUpperBoundAgree h𝒞 hP (chainUpperBoundPick_mem 𝒞 (hsub hα))
      hα (chainUpperBoundPick_dom 𝒞 (hsub hα)),
    fun hα hβ h ↦
      (chainUpperBoundHom_heq 𝒞 h𝒞 hP (hsub hα) (hsub hβ) hα hβ h).symm⟩

private lemma transfiniteNodeCastAlgHom_comp_eq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A B C : TransfiniteNode.{u} R K D}
    (h1 : A = B) (h2 : B = C) (h12 : A = C) (x : A.carrier) :
    transfiniteNodeCastAlgHom h2 (transfiniteNodeCastAlgHom h1 x) =
      transfiniteNodeCastAlgHom h12 x := by
  subst h1 h2
  rfl

private lemma transfiniteNode_deriv_eq_of_eq {R : Type*} {K : Type u} [CommRing R] [Field K]
    [Algebra R K] {D : Derivation R K K} {A B C : TransfiniteNode.{u} R K D}
    (_h1 : A = C) (_h2 : B = C) (h12 : A = B) (x : A.carrier) :
    B.deriv (transfiniteNodeCastAlgHom h12 x) =
      transfiniteNodeCastAlgHom h12 (A.deriv x) := by
  subst h12
  rfl

private lemma exists_transfinite_step_node {R : Type*} {K : Type u} [CommRing R] [Field K]
    [CharZero K] [Algebra R K] (D : Derivation R K K) (M : PartialBlumChain.{u} R K D)
    {α : BlumOrder K} (hα_not : α ∉ M.dom) (hα_lt : ∀ β : BlumOrder K, β < α → β ∈ M.dom) :
    ∃ (N : TransfiniteNode.{u} R K D),
      ∃ (h : ∀ {β} (hβ : β ∈ M.dom), (M.node β hβ).carrier →ₐ[K] N.carrier),
        (∀ {β γ} (hβ : β ∈ M.dom) (hγ : γ ∈ M.dom) (hle : β ≤ γ) x,
          h hγ (M.hom hβ hγ hle x) = h hβ x) ∧
        (∀ {β} (hβ : β ∈ M.dom) x, N.deriv (h hβ x) = h hβ ((M.node β hβ).deriv x)) ∧
        (∀ b : BlumPairData K, α = ↑(b : WithTop (BlumPairData K)) →
          ∃ a : N.carrier,
            evalDiffPoly N.deriv (MvPolynomial.map (algebraMap K N.carrier) b.P) a = 0 ∧
            evalDiffPoly N.deriv (MvPolynomial.map (algebraMap K N.carrier) b.Q) a ≠ 0) := by
  classical
  induction α using WithBot.recBotCoe with
  | bot =>
    exact ⟨⟨K, D, fun _ ↦ rfl, fun _ ↦ hasNoNewConstants_refl D⟩,
      fun hβ ↦ (hα_not (M.lower bot_le hβ)).elim,
      fun hβ ↦ (hα_not (M.lower bot_le hβ)).elim,
      fun hβ ↦ (hα_not (M.lower bot_le hβ)).elim,
      fun _ h ↦ False.elim (WithBot.bot_ne_coe h)⟩
  | coe x =>
    have hbot_lt : (⊥ : BlumOrder K) < ↑x := WithBot.bot_lt_coe x
    have hbot_mem : (⊥ : BlumOrder K) ∈ M.dom := hα_lt ⊥ hbot_lt
    let ι := {β : BlumOrder K // β < ↑x}
    have : Nonempty ι := ⟨⟨⊥, hbot_lt⟩⟩
    let G : ι → Type u := fun β ↦ (M.node β.1 (hα_lt β.1 β.2)).carrier
    let f : ∀ ⦃_a _b : ι⦄, _a ≤ _b → G _a →ₐ[R] G _b := fun _a _b hab ↦
      (M.hom (hα_lt _a.1 _a.2) (hα_lt _b.1 _b.2) hab).restrictScalars R
    have hsys : DirectedSystem G (fun _ _ h ↦ (f h : _ → _)) :=
      { map_self := fun a y ↦ M.hom_id (hα_lt a.1 a.2) y
        map_map := fun {_ _ _} hab hbc y ↦ M.hom_comp _ _ _ hab hbc y }
    let C := DirectLimit G fun _ _ h ↦ f h
    let D_C := directLimitDerivation f (fun a ↦ (M.node a.1 (hα_lt a.1 a.2)).deriv)
      (fun _ _ h y ↦ M.hom_deriv _ _ h y)
    let i₀ : ι := ⟨⊥, hbot_lt⟩
    let φ_K : K →ₐ[R] C := (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀).comp
      (IsScalarTower.toAlgHom R K (M.node ⊥ hbot_mem).carrier)
    let _ : Algebra K C := φ_K.toRingHom.toAlgebra
    let _ : IsScalarTower R K C := IsScalarTower.of_algebraMap_eq fun r ↦ (φ_K.commutes r).symm
    have hcharC : CharZero C := ⟨fun a b hab ↦ by
      let ι₀ : G i₀ →+* C := (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀).toRingHom
      have ha : (a : C) = ι₀ (a : G i₀) := (_root_.map_natCast ι₀ a).symm
      have hb : (b : C) = ι₀ (b : G i₀) := (_root_.map_natCast ι₀ b).symm
      rw [ha, hb] at hab
      exact Nat.cast_injective (ι₀.injective hab)⟩
    have hDC_ext : ∀ y : K, D_C (algebraMap K C y) = algebraMap K C (D y) := fun y ↦
      (directLimitDerivation_of f (fun a ↦ (M.node a.1 (hα_lt a.1 a.2)).deriv)
        (fun _ _ h z ↦ M.hom_deriv _ _ h z) i₀ (algebraMap K _ y)).trans
        (congrArg (DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀)
          ((M.node ⊥ hbot_mem).extends_K y))
    have hDC_nnc : IsAlgClosed D.constantSubfield → HasNoNewConstants D D_C := fun hAlg ↦ by
      rw [hasNoNewConstants_iff]
      intro c hc
      have hnnc_i₀ := directLimit_hasNoNewConstants f
        (fun a ↦ (M.node a.1 (hα_lt a.1 a.2)).deriv) (fun _ _ h y ↦ M.hom_deriv _ _ h y) i₀
        (fun j hj z hz ↦ by
          have hK_nnc := (hasNoNewConstants_iff).mp ((M.node j.1 (hα_lt j.1 j.2)).no_new_const hAlg)
          obtain ⟨c₀, hc₀, rfl⟩ := hK_nnc z hz
          have hmem0 : algebraMap K (G i₀) c₀ ∈ (M.node ⊥ hbot_mem).deriv.constantSubring := by
            rw [mem_constantSubring_iff, (M.node ⊥ hbot_mem).extends_K c₀,
              mem_constantSubfield_iff.mp hc₀, map_zero]
          refine ⟨algebraMap K (G i₀) c₀, mem_constantSubfield_iff.mpr
            (mem_constantSubring_iff.mp hmem0), ?_⟩
          exact (M.hom hbot_mem (hα_lt j.1 j.2) hj).commutes c₀)
        c hc
      obtain ⟨c₁, hc₁, rfl⟩ := hnnc_i₀
      obtain ⟨c₀, hc₀, rfl⟩ := (hasNoNewConstants_iff).mp ((M.node ⊥ hbot_mem).no_new_const hAlg)
        c₁ (mem_constantSubfield_iff.mp hc₁)
      exact ⟨c₀, hc₀, rfl⟩
    let of_K : ∀ {β : BlumOrder K} (hβ : β < ↑x), G ⟨β, hβ⟩ →ₐ[K] C := fun {β} hβ ↦
      { __ := DirectLimit.Algebra.of G (fun _ _ h ↦ f h) ⟨β, hβ⟩
        commutes' := fun c ↦ by
          change DirectLimit.Algebra.of G (fun _ _ h ↦ f h) ⟨β, hβ⟩ (algebraMap K _ c) =
            DirectLimit.Algebra.of G (fun _ _ h ↦ f h) i₀ (algebraMap K _ c)
          rw [← (M.hom hbot_mem (hα_lt β hβ) bot_le).commutes c]
          have hle0 : i₀ ≤ ⟨β, hβ⟩ := (bot_le : (⊥ : BlumOrder K) ≤ β)
          exact DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h ↦ f h)
            (i := i₀) (j := ⟨β, hβ⟩) hle0 (algebraMap K _ c) }
    induction x using WithTop.recTopCoe with
    | top =>
      have htop_absurd : ∀ {β}, β ∈ M.dom →
          ¬ (β < (↑(⊤ : WithTop (BlumPairData K)) : BlumOrder K)) → False :=
        fun {β} hβ hlt ↦ hα_not
          ((le_antisymm (not_lt.mp hlt)
            (WithBot.coe_top (α := WithTop (BlumPairData K)) ▸ (le_top : β ≤ ⊤))) ▸ hβ)
      let N : TransfiniteNode.{u} R K D := ⟨C, D_C, hDC_ext, hDC_nnc⟩
      refine ⟨N, fun {β} hβ ↦
          if hlt : β < ↑(⊤ : WithTop (BlumPairData K)) then of_K hlt
          else (htop_absurd hβ hlt).elim,
        fun {β γ} hβ hγ hle y ↦ by
          dsimp only
          split_ifs with h1 h2
          · exact DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h' ↦ f h')
              (i := ⟨β, h2⟩) (j := ⟨γ, h1⟩) hle y
          · exact (htop_absurd hβ h2).elim
          · exact (htop_absurd hγ h1).elim
          · exact (htop_absurd hγ h1).elim,
        fun {β} hβ y ↦ by
          dsimp only
          split_ifs with h1
          · exact directLimitDerivation_of f (fun a ↦ (M.node a.1 (hα_lt a.1 a.2)).deriv)
              (fun _ _ h' z ↦ M.hom_deriv _ _ h' z) ⟨β, h1⟩ y
          · exact (htop_absurd hβ h1).elim,
        fun _ h ↦ False.elim (WithTop.top_ne_coe (WithBot.coe_injective h))⟩
    | coe b =>
      obtain ⟨F, Q_F, hF, hdegF, hQF0, hdegQF, hFP, L_F, A_F, k, hQ_id⟩ :=
        exists_blumPair_of_extension (algebraMap K C) b.P b.Q b.hP b.hdegP b.hQ b.hdegQ
      obtain ⟨L, _, _, _, _, _, D_L, hDL_ext, hDL_nnc, a, haF, haQF⟩ :=
        exists_oneStep_blum_extension D_C b.order F Q_F hF hdegF hQF0 hdegQF
      let _ : Algebra K L := Algebra.compHom L (algebraMap K C)
      let _ : IsScalarTower K C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
        rw [IsScalarTower.algebraMap_apply K C L ((algebraMap R K) r),
          ← IsScalarTower.algebraMap_apply R K C r, ← IsScalarTower.algebraMap_apply R C L r]
      have hNL_ext : ∀ y : K, D_L (algebraMap K L y) = algebraMap K L (D y) := fun y ↦ by
        rw [IsScalarTower.algebraMap_apply K C L y, hDL_ext, hDC_ext,
          ← IsScalarTower.algebraMap_apply K C L (D y)]
      have hNL_nnc : IsAlgClosed D.constantSubfield → HasNoNewConstants D D_L := fun hAlg ↦ by
        have hnnc_KC := hDC_nnc hAlg
        have hAlg_C : IsAlgClosed D_C.constantSubfield :=
          isAlgClosed_constantSubfield_of_equiv (IsScalarTower.toAlgHom R K C) hDC_ext hnnc_KC
        have hnnc_CL := hDL_nnc hAlg_C
        exact hasNoNewConstants_trans (IsScalarTower.toAlgHom R K C)
          (IsScalarTower.toAlgHom R C L) hnnc_KC hnnc_CL
      let N : TransfiniteNode.{u} R K D := ⟨L, D_L, hNL_ext, hNL_nnc⟩
      let ι_CL : C →ₐ[K] L := IsScalarTower.toAlgHom K C L
      have hcoe_absurd : ∀ {β}, β ∈ M.dom →
          ¬ (β < (↑(b : WithTop (BlumPairData K)) : BlumOrder K)) → False :=
        fun {β} hβ hlt ↦ hα_not (M.lower (not_lt.mp hlt) hβ)
      refine ⟨N, fun {β} hβ ↦
          if hlt : β < (↑(b : WithTop (BlumPairData K)) : BlumOrder K) then ι_CL.comp (of_K hlt)
          else (hcoe_absurd hβ hlt).elim,
        fun {β γ} hβ hγ hle y ↦ by
          dsimp only
          split_ifs with h1 h2
          · simp only [AlgHom.comp_apply]
            congr 1
            exact DirectLimit.Algebra.of_f (G := G) (f := fun _ _ h' ↦ f h')
              (i := ⟨β, h2⟩) (j := ⟨γ, h1⟩) hle y
          · exact (hcoe_absurd hβ h2).elim
          · exact (hcoe_absurd hγ h1).elim
          · exact (hcoe_absurd hγ h1).elim,
        fun {β} hβ y ↦ by
          dsimp only
          split_ifs with h1
          · simp only [AlgHom.comp_apply]
            change D_L (algebraMap C L (of_K h1 y)) =
              algebraMap C L (of_K h1 ((M.node β hβ).deriv y))
            rw [hDL_ext]
            exact congrArg (algebraMap C L)
              (directLimitDerivation_of f (fun a ↦ (M.node a.1 (hα_lt a.1 a.2)).deriv)
                (fun _ _ h' z ↦ M.hom_deriv _ _ h' z) ⟨β, h1⟩ y)
          · exact (hcoe_absurd hβ h1).elim,
        fun b' hb' ↦ by
          obtain rfl : b = b' := Option.some.inj (WithBot.coe_injective hb')
          have hcomp : (algebraMap C L).comp (algebraMap K C) = algebraMap K L :=
            RingHom.ext fun z ↦ (IsScalarTower.algebraMap_apply K C L z).symm
          refine ⟨a, ?_, ?_⟩
          · obtain ⟨U, hU⟩ := hFP
            have hmapP : MvPolynomial.map (algebraMap K L) b.P =
                MvPolynomial.map (algebraMap C L) F * MvPolynomial.map (algebraMap C L) U := by
              have hm := congrArg (MvPolynomial.map (algebraMap C L)) hU
              rwa [map_mul, MvPolynomial.map_map, hcomp] at hm
            rw [hmapP, evalDiffPoly_mul]
            change evalDiffPoly D_L (MvPolynomial.map (algebraMap C L) F) a *
              evalDiffPoly D_L (MvPolynomial.map (algebraMap C L) U) a = 0
            rw [haF, zero_mul]
          · have hmapQ : MvPolynomial.map (algebraMap C L) L_F ^ k *
                MvPolynomial.map (algebraMap K L) b.Q =
                MvPolynomial.map (algebraMap C L) A_F * MvPolynomial.map (algebraMap C L) F +
                  MvPolynomial.map (algebraMap C L) Q_F := by
              have hm := congrArg (MvPolynomial.map (algebraMap C L)) hQ_id
              simpa only [map_mul, map_pow, map_add, MvPolynomial.map_map, hcomp] using hm
            intro hQ0
            apply haQF
            have hev := congrArg (fun g ↦ evalDiffPoly D_L g a) hmapQ
            rw [evalDiffPoly_mul, evalDiffPoly_pow, hQ0, mul_zero,
              evalDiffPoly_add, evalDiffPoly_mul] at hev
            change 0 = evalDiffPoly D_L (MvPolynomial.map (algebraMap C L) A_F) a *
              evalDiffPoly D_L (MvPolynomial.map (algebraMap C L) F) a +
              evalDiffPoly D_L (MvPolynomial.map (algebraMap C L) Q_F) a at hev
            rw [haF, mul_zero, zero_add] at hev
            exact hev.symm⟩

private lemma exists_extend_partialBlumChain {R : Type*} {K : Type u} [CommRing R] [Field K]
    [CharZero K] [Algebra R K] (D : Derivation R K K) (M : PartialBlumChain.{u} R K D)
    {α : BlumOrder K} (hα_not : α ∉ M.dom) (hα_lt : ∀ β : BlumOrder K, β < α → β ∈ M.dom) :
    ∃ M' : PartialBlumChain.{u} R K D, M ≤ M' ∧ α ∈ M'.dom := by
  classical
  have hdom' : IsLowerSet (insert α M.dom) := by
    intro γ δ hδγ hγ
    rcases eq_or_lt_of_le hδγ with rfl | hlt
    · exact hγ
    · rcases Set.mem_insert_iff.mp hγ with rfl | hγM
      · exact Or.inr (hα_lt δ hlt)
      · exact Or.inr (M.lower hlt.le hγM)
  obtain ⟨node_α, hhom_α, hcompat_α, hderiv_α, hsol_α⟩ :=
    exists_transfinite_step_node D M hα_not hα_lt
  let node' : ∀ β : BlumOrder K, β ∈ insert α M.dom → TransfiniteNode.{u} R K D :=
    fun β hβ ↦ if h : β ∈ M.dom then M.node β h else
      have hba : β = α := (Set.mem_insert_iff.mp hβ).resolve_right h
      by subst hba; exact node_α
  have hnode'_M : ∀ {β} (hbM : β ∈ M.dom) (hβ : β ∈ insert α M.dom), node' β hβ = M.node β hbM :=
    fun hbM _ ↦ by dsimp [node']; split_ifs; rfl
  have hnode'_top : ∀ (hα' : α ∈ insert α M.dom), node' α hα' = node_α :=
    fun _ ↦ by dsimp [node']; split_ifs; rfl
  have hnode'_eq_top : ∀ {β} (hβ : β ∈ insert α M.dom), β = α → node' β hβ = node_α :=
    fun {β} hβ hba ↦ by subst hba; exact hnode'_top hβ
  let hom' : ∀ {β γ} (hβ : β ∈ insert α M.dom) (hγ : γ ∈ insert α M.dom), β ≤ γ →
      (node' β hβ).carrier →ₐ[K] (node' γ hγ).carrier := fun {β γ} hβ hγ hle ↦
    if hbM : β ∈ M.dom then
      if hgM : γ ∈ M.dom then
        (transfiniteNodeCastAlgHom (hnode'_M hgM hγ).symm).comp
          ((M.hom hbM hgM hle).comp (transfiniteNodeCastAlgHom (hnode'_M hbM hβ)))
      else
        have hga : γ = α := (Set.mem_insert_iff.mp hγ).resolve_right hgM
        (transfiniteNodeCastAlgHom (hnode'_eq_top hγ hga).symm).comp
          ((hhom_α hbM).comp (transfiniteNodeCastAlgHom (hnode'_M hbM hβ)))
    else
      have hba : β = α := (Set.mem_insert_iff.mp hβ).resolve_right hbM
      have hle_α : α ≤ γ := hba ▸ hle
      have hga : γ = α := (Set.mem_insert_iff.mp hγ).resolve_right fun hgM ↦
        hα_not (M.lower hle_α hgM)
      transfiniteNodeCastAlgHom ((hnode'_eq_top hβ hba).trans (hnode'_eq_top hγ hga).symm)
  have hhom'_M : ∀ {β γ} (hbM : β ∈ M.dom) (hgM : γ ∈ M.dom)
      (hβ : β ∈ insert α M.dom) (hγ : γ ∈ insert α M.dom) (hle : β ≤ γ),
      HEq (hom' hβ hγ hle) (M.hom hbM hgM hle) := fun hbM hgM hβ hγ hle ↦ by
    dsimp [hom']
    split_ifs
    exact (transfiniteNodeCastAlgHom_left_comp_heq (hnode'_M hgM hγ).symm _).trans
      (transfiniteNodeCastAlgHom_right_comp_heq (hnode'_M hbM hβ) (M.hom hbM hgM hle))
  have hhom'_top : ∀ {β} (hbM : β ∈ M.dom) (hβ : β ∈ insert α M.dom)
      (hα' : α ∈ insert α M.dom) (hle : β ≤ α),
      HEq (hom' hβ hα' hle) (hhom_α hbM) := fun hbM hβ hα' hle ↦ by
    dsimp [hom']
    split_ifs
    exact (transfiniteNodeCastAlgHom_left_comp_heq _ _).trans
      (transfiniteNodeCastAlgHom_right_comp_heq (hnode'_M hbM hβ) (hhom_α hbM))
  have hhom'_refl : ∀ {β} (hβ : β ∈ insert α M.dom) (hle : β ≤ β) x,
      hom' hβ hβ hle x = x := fun {β} hβ hle x ↦ by
    by_cases hbM : β ∈ M.dom
    · exact transfiniteNode_self_eq (hnode'_M hbM hβ)
        (hhom'_M hbM hbM hβ hβ hle) (M.hom_id hbM) x
    · dsimp [hom']
      split_ifs
      rfl
  let M' : PartialBlumChain.{u} R K D :=
    { dom := insert α M.dom
      lower := hdom'
      node := node'
      hom := hom'
      hom_id := fun hβ x ↦ hhom'_refl hβ le_rfl x
      hom_comp := fun {β γ δ} hβ hγ hδ h1 h2 x ↦ by
        by_cases hdM : δ ∈ M.dom
        · have hgM : γ ∈ M.dom := M.lower h2 hdM
          have hbM : β ∈ M.dom := M.lower h1 hgM
          exact transfiniteNode_comp_eq (hnode'_M hbM hβ) (hnode'_M hgM hγ) (hnode'_M hdM hδ)
            (hhom'_M hbM hgM hβ hγ h1) (hhom'_M hgM hdM hγ hδ h2)
            (hhom'_M hbM hdM hβ hδ (h1.trans h2)) (M.hom_comp hbM hgM hdM h1 h2) x
        · have hda : δ = α := (Set.mem_insert_iff.mp hδ).resolve_right hdM
          by_cases hgM : γ ∈ M.dom
          · have hbM : β ∈ M.dom := M.lower h1 hgM
            have hle2 : γ ≤ α := hda ▸ h2
            have hle12 : β ≤ α := hda ▸ (h1.trans h2)
            have htop2 : HEq (hom' hγ hδ h2) (hhom_α hgM) := by
              have hg2 : HEq (hom' hγ (hda ▸ hδ) hle2) (hhom_α hgM) :=
                hhom'_top hgM hγ (hda ▸ hδ) hle2
              subst hda
              exact hg2
            have htop12 : HEq (hom' hβ hδ (h1.trans h2)) (hhom_α hbM) := by
              have hg12 : HEq (hom' hβ (hda ▸ hδ) hle12) (hhom_α hbM) :=
                hhom'_top hbM hβ (hda ▸ hδ) hle12
              subst hda
              exact hg12
            exact transfiniteNode_comp_eq (hnode'_M hbM hβ) (hnode'_M hgM hγ)
              (hnode'_eq_top hδ hda) (hhom'_M hbM hgM hβ hγ h1)
              htop2 htop12 (hcompat_α hbM hgM h1) x
          · have hga : γ = α := (Set.mem_insert_iff.mp hγ).resolve_right hgM
            by_cases hbM : β ∈ M.dom
            · have htop1 : HEq (hom' hβ hγ h1) (hhom_α hbM) := by
                have hle1 : β ≤ α := hga ▸ h1
                have hg1 : HEq (hom' hβ (hga ▸ hγ) hle1) (hhom_α hbM) :=
                  hhom'_top hbM hβ (hga ▸ hγ) hle1
                subst hga
                exact hg1
              have htop2 : HEq (hom' hγ hδ h2) (AlgHom.id K node_α.carrier) := by
                have hle2 : α ≤ α := le_rfl
                have hg2 : HEq (hom' (hga ▸ hγ) (hda ▸ hδ) hle2) (AlgHom.id K node_α.carrier) := by
                  dsimp [hom']
                  split_ifs
                  refine transfiniteNode_algHom_heq (hnode'_top (hga ▸ hγ))
                    (hnode'_top (hda ▸ hδ)) _ _ fun x₁ _ hx ↦ ?_
                  exact (transfiniteNodeCastAlgHom_heq _ x₁).trans hx
                subst hga hda
                exact hg2
              have htop12 : HEq (hom' hβ hδ (h1.trans h2)) (hhom_α hbM) := by
                have hle12 : β ≤ α := hda ▸ (h1.trans h2)
                have hg12 : HEq (hom' hβ (hda ▸ hδ) hle12) (hhom_α hbM) :=
                  hhom'_top hbM hβ (hda ▸ hδ) hle12
                subst hda
                exact hg12
              exact transfiniteNode_comp_eq (hnode'_M hbM hβ) (hnode'_eq_top hγ hga)
                (hnode'_eq_top hδ hda) htop1 htop2 htop12 (fun _ ↦ rfl) x
            · simp only [hom', dite_eq_right hbM, dite_eq_right hgM]
              exact transfiniteNodeCastAlgHom_comp_eq _ _ _ x
      hom_deriv := fun {β γ} hβ hγ h x ↦ by
        by_cases hgM : γ ∈ M.dom
        · have hbM : β ∈ M.dom := M.lower h hgM
          exact transfiniteNode_deriv_cast (hnode'_M hbM hβ).symm (hnode'_M hgM hγ).symm
            (hhom'_M hbM hgM hβ hγ h).symm (M.hom_deriv hbM hgM h) x
        · have hga : γ = α := (Set.mem_insert_iff.mp hγ).resolve_right hgM
          by_cases hbM : β ∈ M.dom
          · have hle' : β ≤ α := hga ▸ h
            have htop' : HEq (hom' hβ hγ h) (hhom_α hbM) := by
              have hg' : HEq (hom' hβ (hga ▸ hγ) hle') (hhom_α hbM) :=
                hhom'_top hbM hβ (hga ▸ hγ) hle'
              subst hga
              exact hg'
            exact transfiniteNode_deriv_cast (hnode'_M hbM hβ).symm (hnode'_eq_top hγ hga).symm
              htop'.symm (hderiv_α hbM) x
          · have hba : β = α := (Set.mem_insert_iff.mp hβ).resolve_right hbM
            simp only [hom', dite_eq_right hbM]
            exact transfiniteNode_deriv_eq_of_eq (hnode'_eq_top hβ hba)
              (hnode'_eq_top hγ hga) _ x
      solved := fun b hb ↦ by
        by_cases hbM : (↑(b : WithTop (BlumPairData K)) : BlumOrder K) ∈ M.dom
        · obtain ⟨a, haP, haQ⟩ := M.solved b hbM
          exact transfiniteNode_solved_cast (hnode'_M hbM hb).symm b a haP haQ
        · have hba : (↑(b : WithTop (BlumPairData K)) : BlumOrder K) = α :=
            (Set.mem_insert_iff.mp hb).resolve_right hbM
          obtain ⟨a, haP, haQ⟩ := hsol_α b hba.symm
          exact transfiniteNode_solved_cast (hnode'_eq_top hb hba).symm b a haP haQ }
  exact ⟨M', ⟨@Set.subset_insert (BlumOrder K) α M.dom, fun hβ ↦ (hnode'_M hβ _).symm,
    fun hβ hγ hle ↦ (hhom'_M hβ hγ _ _ hle).symm⟩, Or.inl rfl⟩

/-- **Transfinite Blum step**: for any characteristic-zero differential field `(K, D)`, there
exists a differential field extension `(K₁, D₁)` in the same universe that introduces no new
constants whenever `D.constantSubfield` is algebraically closed and solves every Blum pair `(P, Q)`
over `K`. -/
theorem exists_transfinite_blum_step {R : Type*} {K : Type u} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] (D : Derivation R K K) :
    ∃ (K₁ : Type u) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra R K₁) (_ : Algebra K K₁)
      (_ : IsScalarTower R K K₁) (D₁ : Derivation R K₁ K₁),
      (∀ x : K, D₁ (algebraMap K K₁ x) = algebraMap K K₁ (D x)) ∧
      (IsAlgClosed D.constantSubfield → HasNoNewConstants D D₁) ∧
      ∀ (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) K),
        Irreducible P →
        0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree →
        Q ≠ 0 →
        (MvPolynomial.finSuccEquiv' K (Fin.last n) Q).natDegree <
          (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree →
        ∃ a : K₁,
          evalDiffPoly D₁ (MvPolynomial.map (algebraMap K K₁) P) a = 0 ∧
          evalDiffPoly D₁ (MvPolynomial.map (algebraMap K K₁) Q) a ≠ 0 := by
  let botChain : PartialBlumChain.{u} R K D :=
    { dom := ∅
      lower := fun _ _ _ h ↦ h.elim
      node := fun _ h ↦ h.elim
      hom := fun h ↦ h.elim
      hom_id := fun h ↦ h.elim
      hom_comp := fun h ↦ h.elim
      hom_deriv := fun h ↦ h.elim
      solved := fun _ h ↦ h.elim }
  let _ : Nonempty (PartialBlumChain.{u} R K D) := ⟨botChain⟩
  obtain ⟨M, hM_max⟩ := zorn_le_nonempty
    (fun (𝒞 : Set (PartialBlumChain.{u} R K D)) h𝒞 _ ↦
      ⟨chainUpperBound D 𝒞 h𝒞, fun _ hP ↦ le_chainUpperBound D 𝒞 h𝒞 hP⟩)
  have hM_univ : M.dom = Set.univ := by
    by_contra hne
    have hcomp : M.domᶜ.Nonempty := Set.nonempty_compl.mpr hne
    let α := WellFounded.min wellFounded_lt M.domᶜ hcomp
    have hα_not : α ∉ M.dom := WellFounded.min_mem wellFounded_lt M.domᶜ hcomp
    have hα_lt : ∀ β, β < α → β ∈ M.dom := fun β hlt ↦
      by_contra fun hβ ↦ WellFounded.not_lt_min wellFounded_lt M.domᶜ hβ hlt
    obtain ⟨M', hMM', hα'⟩ := exists_extend_partialBlumChain D M hα_not hα_lt
    have hle := hM_max hMM'
    exact hα_not (hle.dom_sub hα')
  have htop : (↑(⊤ : WithTop (BlumPairData K)) : BlumOrder K) ∈ M.dom := hM_univ ▸ Set.mem_univ _
  let K₁ := (M.node _ htop).carrier
  let D₁ := (M.node _ htop).deriv
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D₁, (M.node _ htop).extends_K, (M.node _ htop).no_new_const, fun n P Q hP hdegP hQ hdegQ ↦ ?_⟩
  let b : BlumPairData K := ⟨n, P, Q, hP, hdegP, hQ, hdegQ⟩
  have hb : (↑(b : WithTop (BlumPairData K)) : BlumOrder K) ∈ M.dom := hM_univ ▸ Set.mem_univ _
  obtain ⟨a₀, haP, haQ⟩ := M.solved b hb
  have hle_top :
      (↑(b : WithTop (BlumPairData K)) : BlumOrder K) ≤ ↑(⊤ : WithTop (BlumPairData K)) :=
    WithBot.coe_le_coe.mpr (le_top : (b : WithTop (BlumPairData K)) ≤ ⊤)
  let ψ : (M.node _ hb).carrier →ₐ[K] K₁ := M.hom hb htop hle_top
  have hψ_deriv : ∀ z : (M.node _ hb).carrier, D₁ (ψ z) = ψ ((M.node _ hb).deriv z) :=
    M.hom_deriv hb htop hle_top
  have hcomp_hom :
      (algebraMap K K₁ : K →+* K₁) = ψ.toRingHom.comp (algebraMap K (M.node _ hb).carrier) := by
    ext x
    exact (ψ.commutes x).symm
  have hcompP : MvPolynomial.map (algebraMap K K₁) P =
      MvPolynomial.map ψ.toRingHom (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.P) := by
    rw [MvPolynomial.map_map, ← hcomp_hom]
  have hcompQ : MvPolynomial.map (algebraMap K K₁) Q =
      MvPolynomial.map ψ.toRingHom (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.Q) := by
    rw [MvPolynomial.map_map, ← hcomp_hom]
  refine ⟨ψ a₀, ?_, ?_⟩
  · rw [hcompP]
    have hev := evalDiffPoly_map (M.node _ hb).deriv D₁ ψ.toRingHom hψ_deriv
      (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.P) a₀
    change evalDiffPoly D₁
      (MvPolynomial.map ψ.toRingHom (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.P))
      (ψ.toRingHom a₀) = 0
    rw [hev, haP, map_zero]
  · rw [hcompQ]
    have hev := evalDiffPoly_map (M.node _ hb).deriv D₁ ψ.toRingHom hψ_deriv
      (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.Q) a₀
    change evalDiffPoly D₁
      (MvPolynomial.map ψ.toRingHom (MvPolynomial.map (algebraMap K (M.node _ hb).carrier) b.Q))
      (ψ.toRingHom a₀) ≠ 0
    rw [hev]
    exact fun h0 ↦ haQ (ψ.injective (h0.trans (map_zero ψ).symm))

end DirectLimitAndTransfinite

/-! ### Countable colimit and differentially algebraic differentially closed extensions -/

section DifferentialClosureExistence

private noncomputable def omegaStep {R : Type*} [CommRing R] (S : RawStage.{u} R) :
    Σ' (S₁ : RawStage.{u} R) (φ : S.carrier →ₐ[R] S₁.carrier),
      (∀ x : S.carrier, S₁.deriv (φ x) = φ (S.deriv x)) ∧
      (IsAlgClosed S.deriv.constantSubfield →
        ∀ c ∈ S₁.deriv.constantSubring, ∃ c₀ ∈ S.deriv.constantSubfield, φ c₀ = c) ∧
      ∀ (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) S.carrier),
        Irreducible P →
        0 < (MvPolynomial.finSuccEquiv' S.carrier (Fin.last n) P).natDegree →
        Q ≠ 0 →
        (MvPolynomial.finSuccEquiv' S.carrier (Fin.last n) Q).natDegree <
          (MvPolynomial.finSuccEquiv' S.carrier (Fin.last n) P).natDegree →
        ∃ a : S₁.carrier,
          evalDiffPoly S₁.deriv (MvPolynomial.map φ.toRingHom P) a = 0 ∧
          evalDiffPoly S₁.deriv (MvPolynomial.map φ.toRingHom Q) a ≠ 0 :=
  let ex := exists_transfinite_blum_step S.deriv
  let K₁ := ex.choose
  let _ : Field K₁ := ex.choose_spec.choose
  let _ : CharZero K₁ := ex.choose_spec.choose_spec.choose
  let _ : Algebra R K₁ := ex.choose_spec.choose_spec.choose_spec.choose
  let _ : Algebra S.carrier K₁ := ex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let _ : IsScalarTower R S.carrier K₁ :=
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let D₁ : Derivation R K₁ K₁ :=
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  ⟨⟨K₁, D₁⟩, IsScalarTower.toAlgHom R S.carrier K₁,
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1,
    fun hAlg ↦ (hasNoNewConstants_iff).mp
      (ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        hAlg),
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩

private noncomputable def omegaTower {R : Type*} [CommRing R] (S₀ : RawStage.{u} R) :
    ℕ → RawStage.{u} R
  | 0 => S₀
  | n + 1 => (omegaStep (omegaTower S₀ n)).1

private noncomputable def omegaTowerSucc {R : Type*} [CommRing R] (S₀ : RawStage.{u} R) (n : ℕ) :
    (omegaTower S₀ n).carrier →ₐ[R] (omegaTower S₀ (n + 1)).carrier :=
  (omegaStep (omegaTower S₀ n)).2.1

private lemma omegaTowerSucc_deriv {R : Type*} [CommRing R] (S₀ : RawStage.{u} R) (n : ℕ)
    (x : (omegaTower S₀ n).carrier) :
    (omegaTower S₀ (n + 1)).deriv (omegaTowerSucc S₀ n x) =
      omegaTowerSucc S₀ n ((omegaTower S₀ n).deriv x) :=
  (omegaStep (omegaTower S₀ n)).2.2.1 x

private noncomputable def omegaTowerAdd {R : Type*} [CommRing R] (S₀ : RawStage.{u} R) (m : ℕ) :
    ∀ k : ℕ, (omegaTower S₀ m).carrier →ₐ[R] (omegaTower S₀ (m + k)).carrier
  | 0 => AlgHom.id R (omegaTower S₀ m).carrier
  | k + 1 => (omegaTowerSucc S₀ (m + k)).comp (omegaTowerAdd S₀ m k)

private def rawStageCastAlgHom {R : Type*} [CommRing R] {S₁ S₂ : RawStage.{u} R} (h : S₁ = S₂) :
    S₁.carrier →ₐ[R] S₂.carrier := by
  subst h
  exact AlgHom.id R S₁.carrier

private lemma rawStageCastAlgHom_heq {R : Type*} [CommRing R] {S₁ S₂ : RawStage.{u} R}
    (h : S₁ = S₂) (x : S₁.carrier) :
    HEq (rawStageCastAlgHom h x) x := by
  subst h
  rfl

private noncomputable def omegaTowerHom {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    {m n : ℕ} (h : m ≤ n) : (omegaTower S₀ m).carrier →ₐ[R] (omegaTower S₀ n).carrier :=
  (rawStageCastAlgHom (congrArg (omegaTower S₀) (Nat.add_sub_cancel' h))).comp
    (omegaTowerAdd S₀ m (n - m))

private lemma omegaTowerHom_heq_add {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    {m n k : ℕ} (h : m ≤ n) (hk : n - m = k) (x : (omegaTower S₀ m).carrier) :
    HEq (omegaTowerHom S₀ h x) (omegaTowerAdd S₀ m k x) := by
  subst hk
  exact rawStageCastAlgHom_heq _ _

private lemma omegaTowerHom_self {R : Type*} [CommRing R] (S₀ : RawStage.{u} R) (m : ℕ)
    (x : (omegaTower S₀ m).carrier) :
    omegaTowerHom S₀ (le_refl m) x = x :=
  eq_of_heq (omegaTowerHom_heq_add S₀ (le_refl m) (Nat.sub_self m) x)

private lemma omegaTowerHom_succ_right {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    {m n : ℕ} (h : m ≤ n) (x : (omegaTower S₀ m).carrier) :
    omegaTowerHom S₀ (Nat.le_succ_of_le h) x =
      omegaTowerSucc S₀ n (omegaTowerHom S₀ h x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hl := omegaTowerHom_heq_add S₀ (Nat.le_succ_of_le (Nat.le_add_right m k))
    (Nat.add_sub_cancel_left m (k + 1)) x
  have hm := omegaTowerHom_heq_add S₀ (Nat.le_add_right m k)
    (Nat.add_sub_cancel_left m k) x
  have hm' : omegaTowerHom S₀ (Nat.le_add_right m k) x = omegaTowerAdd S₀ m k x :=
    eq_of_heq hm
  have hr : HEq (omegaTowerSucc S₀ (m + k) (omegaTowerHom S₀ (Nat.le_add_right m k) x))
      (omegaTowerSucc S₀ (m + k) (omegaTowerAdd S₀ m k x)) := by
    rw [hm']
  exact eq_of_heq (hl.trans hr.symm)

private lemma omegaTowerHom_comp {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : (omegaTower S₀ a).carrier) :
    omegaTowerHom S₀ hbc (omegaTowerHom S₀ hab x) =
      omegaTowerHom S₀ (hab.trans hbc) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  induction k with
  | zero =>
    simp only [Nat.add_zero, omegaTowerHom_self]
  | succ k ih =>
    have hbc' : b ≤ b + k := Nat.le_add_right b k
    exact (omegaTowerHom_succ_right S₀ hbc' (omegaTowerHom S₀ hab x)).trans
      ((congrArg (omegaTowerSucc S₀ (b + k)) (ih hbc')).trans
        (omegaTowerHom_succ_right S₀ (hab.trans hbc') x).symm)

private lemma omegaTowerHom_deriv {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    {m n : ℕ} (h : m ≤ n) (x : (omegaTower S₀ m).carrier) :
    (omegaTower S₀ n).deriv (omegaTowerHom S₀ h x) =
      omegaTowerHom S₀ h ((omegaTower S₀ m).deriv x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    simp only [Nat.add_zero, omegaTowerHom_self]
  | succ k ih =>
    have hmn : m ≤ m + k := Nat.le_add_right m k
    exact (congrArg (omegaTower S₀ (m + k + 1)).deriv (omegaTowerHom_succ_right S₀ hmn x)).trans
      ((omegaTowerSucc_deriv S₀ (m + k) (omegaTowerHom S₀ hmn x)).trans
        ((congrArg (omegaTowerSucc S₀ (m + k)) (ih hmn)).trans
          (omegaTowerHom_succ_right S₀ hmn ((omegaTower S₀ m).deriv x)).symm))

private lemma omegaTower_hasNoNewConstants {R : Type*} [CommRing R] (S₀ : RawStage.{u} R)
    (hAlg : IsAlgClosed S₀.deriv.constantSubfield) (n : ℕ) :
    IsAlgClosed (omegaTower S₀ n).deriv.constantSubfield ∧
      ∀ c ∈ (omegaTower S₀ n).deriv.constantSubring,
        ∃ c₀ ∈ S₀.deriv.constantSubfield, omegaTowerHom S₀ (Nat.zero_le n) c₀ = c := by
  induction n with
  | zero =>
    refine ⟨hAlg, fun c hc ↦ ⟨c, mem_constantSubfield_iff.mpr (mem_constantSubring_iff.mp hc),
      omegaTowerHom_self S₀ 0 c⟩⟩
  | succ n ih =>
    rcases ih with ⟨hAlg_n, hnnc_n⟩
    have hnnc_step := (omegaStep (omegaTower S₀ n)).2.2.2.1 hAlg_n
    let ψn := omegaTowerSucc S₀ n
    let _ : Algebra (omegaTower S₀ n).carrier (omegaTower S₀ (n + 1)).carrier :=
      ψn.toRingHom.toAlgebra
    refine ⟨isAlgClosed_constantSubfield_of_equiv ψn (omegaTowerSucc_deriv S₀ n)
        ((hasNoNewConstants_iff).mpr hnnc_step),
      fun c hc ↦ ?_⟩
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := hnnc_step c hc
    obtain ⟨c₀, hc₀, rfl⟩ := hnnc_n c₁ (mem_constantSubfield_iff.mp hc₁)
    refine ⟨c₀, hc₀, ?_⟩
    rw [← hc₁_eq]
    exact omegaTowerHom_succ_right S₀ (Nat.zero_le n) c₀

/-- **Existence of constant-preserving differentially closed extensions**: every differential field
`(K, D)` in characteristic zero admits a differentially closed differential field extension
`(M, D_M)` in the same universe that introduces no new constants whenever `D.constantSubfield` is
algebraically closed. -/
theorem exists_isDifferentiallyClosed_extension {R : Type*} {K : Type u} [CommRing R] [Field K]
    [CharZero K] [Algebra R K] (D : Derivation R K K) :
    ∃ (M : Type u) (_ : Field M) (_ : CharZero M) (_ : Algebra R M) (_ : Algebra K M)
      (_ : IsScalarTower R K M) (D_M : Derivation R M M),
      (∀ x : K, D_M (algebraMap K M x) = algebraMap K M (D x)) ∧
      (IsAlgClosed D.constantSubfield → HasNoNewConstants D D_M) ∧
      IsDifferentiallyClosed D_M := by
  let S₀ : RawStage.{u} R := ⟨K, D⟩
  let G : ℕ → Type u := fun n ↦ (omegaTower S₀ n).carrier
  let f : ∀ ⦃m n : ℕ⦄, m ≤ n → G m →ₐ[R] G n := fun _ _ h ↦ omegaTowerHom S₀ h
  have hsys : DirectedSystem G (fun _ _ h ↦ (f h : _ → _)) :=
    { map_self := fun m x ↦ omegaTowerHom_self S₀ m x
      map_map := fun {_ _ _} hab hbc x ↦ omegaTowerHom_comp S₀ hab hbc x }
  let M := DirectLimit G fun m n h ↦ f h
  let D_M : Derivation R M M :=
    directLimitDerivation f (fun n ↦ (omegaTower S₀ n).deriv)
      (fun _ _ h x ↦ omegaTowerHom_deriv S₀ h x)
  let φ₀ : K →ₐ[R] M := DirectLimit.Algebra.of G (fun _ _ h ↦ f h) 0
  have hcharM : CharZero M := ⟨fun a b hab ↦ by
    have ha : (a : M) = φ₀ (a : K) := (_root_.map_natCast φ₀.toRingHom a).symm
    have hb : (b : M) = φ₀ (b : K) := (_root_.map_natCast φ₀.toRingHom b).symm
    rw [ha, hb] at hab
    exact Nat.cast_injective (φ₀.injective hab)⟩
  let _ : Algebra K M := φ₀.toRingHom.toAlgebra
  let _ : IsScalarTower R K M := IsScalarTower.of_algebraMap_eq fun r ↦ (φ₀.commutes r).symm
  have hDM_ext : ∀ x : K, D_M (algebraMap K M x) = algebraMap K M (D x) := fun x ↦ by
    change D_M (φ₀ x) = φ₀ (D x)
    exact directLimitDerivation_of f (fun n ↦ (omegaTower S₀ n).deriv)
      (fun _ _ h y ↦ omegaTowerHom_deriv S₀ h y) 0 x
  have hDM_nnc : IsAlgClosed D.constantSubfield → HasNoNewConstants D D_M := fun hAlg ↦
    (hasNoNewConstants_iff).mpr
      (directLimit_hasNoNewConstants f (fun n ↦ (omegaTower S₀ n).deriv)
        (fun _ _ h y ↦ omegaTowerHom_deriv S₀ h y) 0
        fun n _ c hc ↦ (omegaTower_hasNoNewConstants S₀ hAlg n).2 c hc)
  have hDM_DC : IsDifferentiallyClosed D_M := by
    refine ⟨fun n P Q hP hdegP hQ hdegQ ↦ ?_⟩
    obtain ⟨m, P₀, Q₀, rfl, rfl⟩ := directLimit_exists_mvPolynomial_map f n P Q
    let ι_m : G m →+* M := (DirectLimit.Algebra.of G (fun a b h ↦ f h) m).toRingHom
    let map_ι : MvPolynomial (Fin (n + 1)) (G m) →+* MvPolynomial (Fin (n + 1)) M :=
      MvPolynomial.map ι_m
    let map_ι_n : MvPolynomial (Fin n) (G m) →+* MvPolynomial (Fin n) M :=
      MvPolynomial.map ι_m
    have hinj_m : Function.Injective ι_m := ι_m.injective
    have hinj_mn : Function.Injective map_ι_n := MvPolynomial.map_injective ι_m hinj_m
    have hunit_of_map : ∀ F₀ : MvPolynomial (Fin (n + 1)) (G m),
        IsUnit (map_ι F₀) → IsUnit F₀ := fun F₀ hUF ↦ by
      obtain ⟨r, hr, hCr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hUF
      have hr_eq : ι_m (MvPolynomial.constantCoeff F₀) = r := by
        have h0 := congrArg MvPolynomial.constantCoeff hCr
        simpa [map_ι] using h0
      have hF0_C : F₀ = MvPolynomial.C (MvPolynomial.constantCoeff F₀) := by
        apply MvPolynomial.map_injective ι_m hinj_m
        calc MvPolynomial.map ι_m F₀ = MvPolynomial.C r := hCr
          _ = MvPolynomial.C (ι_m (MvPolynomial.constantCoeff F₀)) := by rw [hr_eq]
          _ = MvPolynomial.map ι_m (MvPolynomial.C (MvPolynomial.constantCoeff F₀)) :=
              (MvPolynomial.map_C ι_m _).symm
      have hc0 : MvPolynomial.constantCoeff F₀ ≠ 0 := fun h0 ↦
        hr.ne_zero (by rw [← hr_eq, h0, map_zero])
      rw [hF0_C]
      exact (IsUnit.mk0 (MvPolynomial.constantCoeff F₀) hc0).map MvPolynomial.C
    have hP₀ : Irreducible P₀ := by
      refine ⟨fun hU ↦ hP.not_isUnit (hU.map map_ι), fun A₀ B₀ hAB ↦ ?_⟩
      have hmap : map_ι P₀ = map_ι A₀ * map_ι B₀ := by rw [hAB, map_mul]
      rcases hP.isUnit_or_isUnit hmap with hUA | hUB
      · exact Or.inl (hunit_of_map A₀ hUA)
      · exact Or.inr (hunit_of_map B₀ hUB)
    have hdegP₀ : 0 < (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀).natDegree := by
      have hmap_deg : (Polynomial.map map_ι_n
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀)).natDegree =
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀).natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj_mn _
      rw [← MvPolynomial.finSuccEquiv'_map] at hmap_deg
      rw [← hmap_deg]
      exact hdegP
    have hQ₀ : Q₀ ≠ 0 := fun h ↦ hQ (by rw [h, map_zero])
    have hdegQ₀ : (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) Q₀).natDegree <
        (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀).natDegree := by
      have hmap_degQ : (Polynomial.map map_ι_n
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) Q₀)).natDegree =
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) Q₀).natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj_mn _
      have hmap_degP : (Polynomial.map map_ι_n
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀)).natDegree =
          (MvPolynomial.finSuccEquiv' (G m) (Fin.last n) P₀).natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj_mn _
      rw [← MvPolynomial.finSuccEquiv'_map] at hmap_degQ hmap_degP
      rw [← hmap_degQ, ← hmap_degP]
      exact hdegQ
    obtain ⟨a₀, haP, haQ⟩ := (omegaStep (omegaTower S₀ m)).2.2.2.2 n P₀ Q₀ hP₀ hdegP₀ hQ₀ hdegQ₀
    let a₁ : G (m + 1) := a₀
    have haP₁ : evalDiffPoly (omegaTower S₀ (m + 1)).deriv
        (MvPolynomial.map (omegaTowerSucc S₀ m).toRingHom P₀) a₁ = 0 := haP
    have haQ₁ : evalDiffPoly (omegaTower S₀ (m + 1)).deriv
        (MvPolynomial.map (omegaTowerSucc S₀ m).toRingHom Q₀) a₁ ≠ 0 := haQ
    let ψ : G (m + 1) →ₐ[R] M := DirectLimit.Algebra.of G (fun a b h ↦ f h) (m + 1)
    have hψ_deriv : ∀ z : G (m + 1), D_M (ψ z) = ψ ((omegaTower S₀ (m + 1)).deriv z) :=
      directLimitDerivation_of f (fun k ↦ (omegaTower S₀ k).deriv)
        (fun _ _ h y ↦ omegaTowerHom_deriv S₀ h y) (m + 1)
    have hι_eq : ι_m = ψ.toRingHom.comp (omegaTowerSucc S₀ m).toRingHom := by
      ext z
      have hof := (DirectLimit.Algebra.of_f (G := G) (f := fun a b h ↦ f h)
        (i := m) (j := m + 1) (Nat.le_succ m) z).symm
      have hstep : f (Nat.le_succ m) z = omegaTowerSucc S₀ m z :=
        (omegaTowerHom_succ_right S₀ (le_refl m) z).trans
          (congrArg (omegaTowerSucc S₀ m) (omegaTowerHom_self S₀ m z))
      exact hof.trans (congrArg ψ hstep)
    refine ⟨ψ a₁, ?_, ?_⟩
    · change evalDiffPoly D_M (MvPolynomial.map ι_m P₀) (ψ a₁) = 0
      rw [hι_eq, ← MvPolynomial.map_map]
      exact (evalDiffPoly_map (omegaTower S₀ (m + 1)).deriv D_M ψ.toRingHom hψ_deriv
        (MvPolynomial.map (omegaTowerSucc S₀ m).toRingHom P₀) a₁).trans
        ((congrArg ψ.toRingHom haP₁).trans (map_zero ψ.toRingHom))
    · change evalDiffPoly D_M (MvPolynomial.map ι_m Q₀) (ψ a₁) ≠ 0
      rw [hι_eq, ← MvPolynomial.map_map]
      have hev := evalDiffPoly_map (omegaTower S₀ (m + 1)).deriv D_M ψ.toRingHom hψ_deriv
        (MvPolynomial.map (omegaTowerSucc S₀ m).toRingHom Q₀) a₁
      intro h0
      exact haQ₁ (ψ.injective (hev.symm.trans (h0.trans (map_zero ψ.toRingHom).symm)))
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D_M, hDM_ext, hDM_nnc, hDM_DC⟩

/-- **Existence of differentially algebraic differentially closed extensions**: every differential
field `(F, D_F)` of characteristic zero admits a differentially algebraic, differentially closed
extension `(K, D_K)` in the same universe, introducing no new constants whenever
`D_F.constantSubfield` is algebraically closed. -/
theorem exists_diffAlgebraic_isDifferentiallyClosed_extension {R : Type*} {F : Type u}
    [CommRing R] [Field F] [CharZero F] [Algebra R F] (D_F : Derivation R F F) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : Algebra R K) (_ : Algebra F K)
      (_ : IsScalarTower R F K) (D_K : Derivation R K K),
      (∀ x : F, D_K (algebraMap F K x) = algebraMap F K (D_F x)) ∧
      IsDifferentiallyClosed D_K ∧
      (∀ a : K, IsDiffAlgebraic F D_K a) ∧
      (IsAlgClosed D_F.constantSubfield → HasNoNewConstants D_F D_K) := by
  obtain ⟨M, _, _, _, _, _, D_M, h_ext, h_nnc, _⟩ :=
    exists_isDifferentiallyClosed_extension D_F
  refine ⟨diffAlgebraicSubfield F D_M h_ext, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, diffAlgebraicSubfieldDerivation F D_M h_ext,
    fun x ↦ Subtype.ext (by rw [coe_diffAlgebraicSubfieldDerivation]; exact h_ext x),
    isDifferentiallyClosed_diffAlgebraicSubfield F D_M h_ext,
    isDiffAlgebraic_diffAlgebraicSubfield F D_M h_ext,
    fun hAlg ↦ hasNoNewConstants_diffAlgebraicSubfield D_F D_M h_ext (h_nnc hAlg)⟩

end DifferentialClosureExistence

end PaperLib.Derivation

namespace PaperLib.RatFunc

open _root_.RatFunc _root_.Derivation

/-- **Differentially algebraic differentially closed extension of rational function fields**: over
any algebraically closed field `C` of characteristic zero, the differential rational function field
`(RatFunc C, RatFunc.derivation C)` admits a differentially algebraic, differentially closed
extension `(K, D_K)` in the same universe introducing no new constants. -/
theorem exists_diffAlgebraic_isDifferentiallyClosed_extension (C : Type u) [Field C] [CharZero C]
    [IsAlgClosed C] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (_ : Algebra (RatFunc C) K)
      (_ : IsScalarTower C (RatFunc C) K) (D_K : Derivation C K K),
      (∀ x : RatFunc C, D_K (algebraMap (RatFunc C) K x) = algebraMap (RatFunc C) K
        (RatFunc.derivation C x)) ∧
      PaperLib.Derivation.IsDifferentiallyClosed D_K ∧
      (∀ a : K, PaperLib.Derivation.IsDiffAlgebraic (RatFunc C) D_K a) ∧
      HasNoNewConstants (RatFunc.derivation C) D_K := by
  have hsimp : (Polynomial.derivative' : Derivation C C[X] C[X]).IsSimpleDifferentialRing :=
    Polynomial.isSimpleDifferentialRing_derivative'
  let ψ : C →+* (RatFunc.derivation C).constantSubfield :=
    RingHom.codRestrict (algebraMap C (RatFunc C))
      (RatFunc.derivation C).constantSubfield.toSubring
      fun c ↦ mem_constantSubfield_iff.mpr (Derivation.map_algebraMap (RatFunc.derivation C) c)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ (algebraMap C (RatFunc C)).injective (congrArg Subtype.val hxy),
      fun q ↦ ?_⟩
    have hq_mem : (q : RatFunc C) ∈
        ((Polynomial.derivative' : Derivation C C[X] C[X]).localization C[X]⁰
          (RatFunc C)).constantSubfield :=
      mem_constantSubfield_iff.mpr (mem_constantSubfield_iff.mp q.2)
    obtain ⟨p, hp, hpeq⟩ :=
      hsimp.exists_mem_constantSubring_of_mem_constantSubfield hq_mem
    have hp_deg : p.natDegree = 0 :=
      Polynomial.derivative_eq_zero.mp (mem_constantSubring_iff.mp hp)
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    change algebraMap C (RatFunc C) (p.coeff 0) = (q : RatFunc C)
    rw [← hpeq, IsScalarTower.algebraMap_apply C C[X] (RatFunc C), Polynomial.algebraMap_eq,
      ← Polynomial.eq_C_of_natDegree_eq_zero hp_deg]
  let e := RingEquiv.ofBijective ψ hbij
  let e₀ : (RatFunc.derivation C).constantSubfield →+* C := e.symm.toRingHom
  have hAlg : IsAlgClosed (RatFunc.derivation C).constantSubfield := by
    refine IsAlgClosed.of_exists_root (RatFunc.derivation C).constantSubfield fun p _ hp ↦ ?_
    have hdeg : (p.map e₀).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
      exact (Polynomial.degree_pos_of_irreducible hp).ne'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e₀) hdeg
    refine ⟨e r, e.symm.injective ?_⟩
    rw [map_zero]
    have hev : e₀ (p.eval (e r)) = (p.map e₀).eval (e.symm (e r)) := by
      change e₀ (p.eval₂ (RingHom.id _) (e r)) =
        (p.map e₀).eval₂ (RingHom.id _) (e₀ (e r))
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, RingHom.comp_id, RingHom.id_comp]
    change e₀ (p.eval (e r)) = 0
    rw [hev, e.symm_apply_apply]
    exact hr
  obtain ⟨K, _, _, _, _, _, D_K, h_ext, h_dc, h_da, h_nnc⟩ :=
    PaperLib.Derivation.exists_diffAlgebraic_isDifferentiallyClosed_extension (RatFunc.derivation C)
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D_K, h_ext, h_dc, h_da, h_nnc hAlg⟩

end PaperLib.RatFunc
