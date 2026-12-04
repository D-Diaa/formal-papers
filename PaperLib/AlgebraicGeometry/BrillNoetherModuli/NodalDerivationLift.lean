module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LocalNodeLift
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ArtinTowerKoszul
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local Derivation Lifting and Nodal Smoothing Sections

Purely commutative-algebraic core for Pillar 1 of the Hartshorne–Hirschowitz unobstructed nodal
smoothing proof:

1. `exists_derivation_smul_eq_of_smooth_prime`: at any smooth prime `q` (`Fitt₁(Ω[B/k]) ≰ q`),
   every normal section `ξ : I.Cotangent →ₗ[B] B` lifts up to a denominator `s ∉ q` to a
   `k`-derivation `D : Derivation k P B` restricted to `I`.
2. `derivation_mem_maximalIdeal_of_mem_sq`: at a singular maximal ideal `m ≥ I`, every derivation
   `D : Derivation k P B` sends every `g' ∈ I` with `g' ∈ 𝔪_Q²` into `m / I`.
3. `exists_local_nodal_smoothing_section`: constructs a chart normal section
   `ζ : I₀.Cotangent →ₗ[B₀] B₀` non-vanishing on a local quadratic nodal equation `g' ∈ 𝔪_Q²` at
   every singular maximal ideal `m ≥ I₀`.
4. `nodal_smoothing_invariant_of_local_node_presentation`: transfers the non-vanishing smoothing
   condition at a node from any witness `g' ∈ I₀ ∩ 𝔪_Q²` to the quadratic equation `g''` of any
   local LCI nodal presentation.
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped Matrix

namespace TauCeti.AlgebraicGeometry.BrillNoetherModuli

section AlgebraicLifting

/-- Helper: mapping a maximal ideal `m ≥ I` along `Ideal.Quotient.mk I` yields a maximal ideal. -/
private theorem isMaximal_map_mk {R : Type*} [CommRing R] {I m : Ideal R}
    [hm : m.IsMaximal] (hIm : I ≤ m) :
    (m.map (Ideal.Quotient.mk I)).IsMaximal := by
  have hcomap : (m.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm]
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hm.ne_top ((Ideal.eq_top_iff_one m).mpr ?_),
    fun J x hle hxm hxJ => ?_⟩
  · rw [← hcomap]; change Ideal.Quotient.mk I 1 ∈ m.map (Ideal.Quotient.mk I); simpa using h1
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hr : r ∉ m := fun h => hxm (Ideal.mem_map_of_mem _ h)
  have htop : J.comap (Ideal.Quotient.mk I) = ⊤ := by
    by_contra hne
    exact hr ((hm.eq_of_le hne fun a ha => hle (Ideal.mem_map_of_mem _ ha)) ▸ hxJ)
  have h1 : (1 : R) ∈ J.comap (Ideal.Quotient.mk I) := htop ▸ trivial
  simpa using h1

/-- Helper: localized quotient surjection `Localization.AtPrime m →ₐ[k] Localization.AtPrime mB`
with kernel `I₀.map (algebraMap P₀ _)`. -/
private theorem localization_quotient_surjection
    {k P₀ : Type*} [CommRing k] [CommRing P₀] [Algebra k P₀]
    (I₀ : Ideal P₀) (m : Ideal P₀) [m.IsPrime] (hIm : I₀ ≤ m) :
    let mB : Ideal (P₀ ⧸ I₀) := m.map (Ideal.Quotient.mk I₀)
    have _ : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    ∃ π : Localization.AtPrime m →ₐ[k] Localization.AtPrime mB,
      Function.Surjective π ∧
      (∀ p : P₀, π (algebraMap P₀ (Localization.AtPrime m) p) =
        algebraMap (P₀ ⧸ I₀) (Localization.AtPrime mB) (Ideal.Quotient.mk I₀ p)) ∧
      RingHom.ker (π : Localization.AtPrime m →+* Localization.AtPrime mB) =
        I₀.map (algebraMap P₀ (Localization.AtPrime m)) := by
  intro mB hprim
  let B := P₀ ⧸ I₀
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB
  have hcomap : mB.comap (Ideal.Quotient.mk I₀) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hIm]
  have hT : m.primeCompl.map (Ideal.Quotient.mk I₀) = mB.primeCompl := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨q, hqm, hqp⟩ hmem
      have hq_mem : q ∈ mB.comap (Ideal.Quotient.mk I₀) := by
        change Ideal.Quotient.mk I₀ q ∈ mB
        rwa [hqp]
      exact hqm (hcomap ▸ hq_mem)
    · intro hp
      refine ⟨p, ?_, rfl⟩
      intro hpm
      exact hp (Ideal.mem_map_of_mem _ hpm)
  have _ : IsLocalization (m.primeCompl.map (Ideal.Quotient.mk I₀)) A := by
    rw [hT]; infer_instance
  let π₀ : Q →+* A :=
    IsLocalization.map A (Ideal.Quotient.mk I₀) (hT.symm ▸ m.primeCompl.le_comap_map)
  have hπ₀ : ∀ p : P₀, π₀ (algebraMap P₀ Q p) = algebraMap B A (Ideal.Quotient.mk I₀ p) :=
    fun p => IsLocalization.map_eq _ p
  let π : Q →ₐ[k] A :=
    { π₀ with
      commutes' := fun a => by
        change π₀ (algebraMap k Q a) = algebraMap k A a
        rw [IsScalarTower.algebraMap_apply k P₀ Q, hπ₀, ← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply k P₀ B, ← IsScalarTower.algebraMap_apply k B A] }
  have hπ_surj : Function.Surjective π :=
    IsLocalization.map_surjective_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : Q →+* A) = I₀.map (algebraMap P₀ Q) := by
    have hk := IsLocalization.ker_map (S := Q) A (Ideal.Quotient.mk I₀) hT
    rw [Ideal.mk_ker] at hk
    exact hk
  exact ⟨π, hπ_surj, hπ₀, hker⟩

/-- Helper: clear denominators of a localized derivation `D_Q : Derivation k Q A` agreeing with
`ξ` on `I`, producing `s ∉ m / I` and `D : Derivation k P B` with `D = s * ξ` on `I`. -/
private theorem clear_local_derivation_denominators
    {k : Type*} [Field k] {r : ℕ}
    (I m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I ≤ m)
    [(m.map (Ideal.Quotient.mk I)).IsPrime]
    (ξ : I.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I] (MvPolynomial (Fin r) k ⧸ I))
    [Algebra (Localization.AtPrime m)
      (Localization.AtPrime (m.map (Ideal.Quotient.mk I)))]
    (D_Q : Derivation k (Localization.AtPrime m)
      (Localization.AtPrime (m.map (Ideal.Quotient.mk I))))
    (hAlg : ∀ p : MvPolynomial (Fin r) k,
      algebraMap (Localization.AtPrime m)
        (Localization.AtPrime (m.map (Ideal.Quotient.mk I)))
        (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) p) =
      algebraMap (MvPolynomial (Fin r) k ⧸ I)
        (Localization.AtPrime (m.map (Ideal.Quotient.mk I))) (Ideal.Quotient.mk I p))
    (hDQ_I : ∀ (p : MvPolynomial (Fin r) k) (hp : p ∈ I),
      D_Q (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) p) =
      algebraMap (MvPolynomial (Fin r) k ⧸ I)
        (Localization.AtPrime (m.map (Ideal.Quotient.mk I))) (ξ (I.toCotangent ⟨p, hp⟩))) :
    ∃ (s : MvPolynomial (Fin r) k ⧸ I)
      (D : Derivation k (MvPolynomial (Fin r) k) (MvPolynomial (Fin r) k ⧸ I)),
      s ∉ m.map (Ideal.Quotient.mk I) ∧ ∀ (p : MvPolynomial (Fin r) k) (hp : p ∈ I),
        D p = s * ξ (I.toCotangent ⟨p, hp⟩) := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I
  let mB : Ideal B := m.map (Ideal.Quotient.mk I)
  have _ : mB.IsMaximal := isMaximal_map_mk hIm
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB
  choose pX hdenX using fun i : Fin r =>
    IsLocalization.surj mB.primeCompl (D_Q (algebraMap P Q (MvPolynomial.X i)))
  let numX : Fin r → B := fun i => (pX i).1
  let denX : Fin r → mB.primeCompl := fun i => (pX i).2
  let s₁ : mB.primeCompl := ∏ i : Fin r, denX i
  let bX : Fin r → B := fun i => (∏ j ∈ Finset.univ.erase i, (denX j : B)) * numX i
  let D₁ : Derivation k P B := MvPolynomial.mkDerivation k bX
  have hD₁_X : ∀ i : Fin r,
      algebraMap B A (D₁ (MvPolynomial.X i)) =
        algebraMap B A (s₁ : B) * D_Q (algebraMap P Q (MvPolynomial.X i)) := by
    intro i
    rw [show D₁ (MvPolynomial.X i) = bX i from MvPolynomial.mkDerivation_X k bX i]
    have hprod : (s₁ : B) = (∏ j ∈ Finset.univ.erase i, (denX j : B)) * (denX i : B) := by
      change (mB.primeCompl.subtype s₁) = _
      rw [show s₁ = ∏ j : Fin r, denX j from rfl, map_prod,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rfl
    dsimp only [bX]
    rw [hprod, map_mul, map_mul, mul_assoc, mul_comm (algebraMap B A (denX i : B)), hdenX i]
  have hD₁_eq : ∀ p : P,
      algebraMap B A (D₁ p) = algebraMap B A (s₁ : B) * D_Q (algebraMap P Q p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : D₁ (MvPolynomial.C c) = 0 := D₁.map_algebraMap c
      have h2 : algebraMap P Q (MvPolynomial.C c) = algebraMap k Q c := rfl
      rw [h1, map_zero, h2, D_Q.map_algebraMap, mul_zero]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [D₁.map_add, map_add (algebraMap B A), map_add (algebraMap P Q), D_Q.map_add,
        mul_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [D₁.leibniz, map_add (algebraMap B A), map_mul (algebraMap P Q), D_Q.leibniz, mul_add,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        map_mul (algebraMap B A), map_mul (algebraMap B A), hD₁_X i, ih, hAlg p₁,
        hAlg (MvPolynomial.X i)]
      have hmk : ∀ q : P, algebraMap P B q = Ideal.Quotient.mk I q := fun _ => rfl
      simp only [hmk]
      dsimp only [A, B, mB]
      ring
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I)
  have hkill : ∀ f : S, ∃ u : mB.primeCompl,
      (u : B) * (D₁ f.1 - (s₁ : B) * ξ (I.toCotangent ⟨f.1, hS ▸ Ideal.subset_span f.2⟩)) = 0 := by
    intro f
    have hfI : f.1 ∈ I := hS ▸ Ideal.subset_span f.2
    have hloc : algebraMap B A (D₁ f.1) =
        algebraMap B A ((s₁ : B) * ξ (I.toCotangent ⟨f.1, hfI⟩)) := by
      rw [hD₁_eq f.1, hDQ_I f.1 hfI, map_mul]
    obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := mB.primeCompl) hloc
    exact ⟨u, by rw [mul_sub, sub_eq_zero]; exact hu⟩
  choose uS huS using hkill
  let u : mB.primeCompl := ∏ f ∈ S.attach, uS f
  refine ⟨(u : B) * (s₁ : B), (u : B) • D₁, (u * s₁).2, ?_⟩
  let lhs : I →ₗ[P] B :=
    { toFun := fun x => ((u : B) • D₁) x.1
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun a x => by
        change (u : B) * D₁ (a * x.1) = Ideal.Quotient.mk I a * ((u : B) * D₁ x.1)
        rw [D₁.leibniz]
        have hx0 : Ideal.Quotient.mk I x.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr x.2
        change (u : B) * (Ideal.Quotient.mk I a * D₁ x.1 + Ideal.Quotient.mk I x.1 * D₁ a) = _
        rw [hx0, zero_mul, add_zero]; ring }
  let rhs : I →ₗ[P] B :=
    { toFun := fun x => ((u : B) * (s₁ : B)) * ξ (I.toCotangent x)
      map_add' := fun x y => by rw [map_add, map_add, mul_add]
      map_smul' := fun a x => by
        change ((u : B) * (s₁ : B)) * ξ (I.toCotangent (a • x)) =
          Ideal.Quotient.mk I a * (((u : B) * (s₁ : B)) * ξ (I.toCotangent x))
        rw [map_smul]
        change ((u : B) * (s₁ : B)) * ξ (Ideal.Quotient.mk I a • I.toCotangent x) = _
        rw [ξ.map_smul, smul_eq_mul]; ring }
  have heq : lhs = rhs := by
    apply LinearMap.ext
    rintro ⟨p, hp⟩
    rw [← hS] at hp
    refine Submodule.span_induction (p := fun p hp =>
      lhs ⟨p, hS ▸ hp⟩ = rhs ⟨p, hS ▸ hp⟩) ?_ ?_ ?_ ?_ hp
    · intro f hf
      change (u : B) * D₁ f =
        ((u : B) * (s₁ : B)) * ξ (I.toCotangent ⟨f, hS ▸ Ideal.subset_span hf⟩)
      have hfac : (u : B) = (∏ g ∈ S.attach.erase ⟨f, hf⟩, (uS g : B)) * (uS ⟨f, hf⟩ : B) := by
        change (mB.primeCompl.subtype u) = _
        rw [show u = ∏ g ∈ S.attach, uS g from rfl, map_prod,
          ← Finset.prod_erase_mul _ _ (Finset.mem_attach S ⟨f, hf⟩)]
        rfl
      have h0 := huS ⟨f, hf⟩
      rw [mul_sub, sub_eq_zero] at h0
      rw [hfac, mul_assoc, h0, ← mul_assoc, ← mul_assoc]
    · change lhs 0 = rhs 0; rw [map_zero, map_zero]
    · intro x y hx hy ihx ihy
      have hsum : (⟨x + y, hS ▸ Ideal.add_mem _ hx hy⟩ : I) =
          ⟨x, hS ▸ hx⟩ + ⟨y, hS ▸ hy⟩ := rfl
      rw [hsum, map_add, map_add, ihx, ihy]
    · intro a x hx ihx
      have hsm : (⟨a • x, hS ▸ Ideal.mul_mem_left _ a hx⟩ : I) = a • ⟨x, hS ▸ hx⟩ := rfl
      rw [hsm, map_smul, map_smul, ihx]
  intro p hp
  exact LinearMap.congr_fun heq ⟨p, hp⟩

/-- **Smooth-locus local lifting**: at a prime `q` of `B = P ⧸ I` where `Fitt₁(Ω[B/k]) ≰ q`,
any normal section `ξ : I.Cotangent →ₗ[B] B` agrees up to a scalar `s ∉ q` with a `k`-derivation
`D : Derivation k P B` restricted to `I`. -/
theorem exists_derivation_smul_eq_of_smooth_prime
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 1 ≤ r)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hsyn : ∀ (p : Ideal (MvPolynomial (Fin r) k ⧸ I)) [p.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I, a ∉ p ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a))
    (q : Ideal (MvPolynomial (Fin r) k ⧸ I)) [q.IsPrime]
    (hsmooth : ¬ (fittingIdeal (MvPolynomial (Fin r) k ⧸ I)
        Ω[(MvPolynomial (Fin r) k ⧸ I)⁄k] 1 ≤ q))
    (ξ : I.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I] (MvPolynomial (Fin r) k ⧸ I)) :
    ∃ (s : MvPolynomial (Fin r) k ⧸ I)
      (D : Derivation k (MvPolynomial (Fin r) k) (MvPolynomial (Fin r) k ⧸ I)),
      s ∉ q ∧ ∀ (p : MvPolynomial (Fin r) k) (hp : p ∈ I),
        D p = s * ξ (I.toCotangent ⟨p, hp⟩) := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I
  let Jsing := fittingIdeal B Ω[B⁄k] 1
  -- Since `B` is Jacobson, pick a maximal ideal `m ≥ I` whose image `mB = m/I` satisfies `q ≤ mB`
  -- and `¬ (Jsing ≤ mB)`.
  have _ : IsJacobsonRing P := MvPolynomial.isJacobsonRing
  have _ : IsJacobsonRing B := isJacobsonRing_quotient
  have ⟨m, hm_max, hIm, hqmB, hJmB⟩ :
      ∃ m : Ideal P, m.IsMaximal ∧ I ≤ m ∧
        q ≤ m.map (Ideal.Quotient.mk I) ∧ ¬ (Jsing ≤ m.map (Ideal.Quotient.mk I)) := by
    have ⟨m₀, hm₀_max, hqm₀, hJm₀⟩ : ∃ m₀ : Ideal B, m₀.IsMaximal ∧ q ≤ m₀ ∧ ¬ (Jsing ≤ m₀) := by
      by_contra hall
      push Not at hall
      have hq_eq : q = sInf {M : Ideal B | q ≤ M ∧ M.IsMaximal} := by
        have hj := (isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing B)) q
          inferInstance
        simpa [Ideal.jacobson] using hj.symm
      apply hsmooth
      rw [hq_eq, le_sInf_iff]
      rintro M ⟨hqM, hMmax⟩
      exact hall M hMmax hqM
    let m : Ideal P := m₀.comap (Ideal.Quotient.mk I)
    have _ : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hIm : I ≤ m := fun x hx => by
      change Ideal.Quotient.mk I x ∈ m₀
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem m₀
    have hm_map : m.map (Ideal.Quotient.mk I) = m₀ :=
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m₀
    exact ⟨m, inferInstance, hIm, hm_map.symm ▸ hqm₀, hm_map.symm ▸ hJm₀⟩
  let mB : Ideal B := m.map (Ideal.Quotient.mk I)
  have _ : mB.IsMaximal := isMaximal_map_mk hIm
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB
  obtain ⟨a, ha_not, hSyn_a⟩ := hsyn mB
  have _ := hSyn_a
  have hfit_top : fittingIdeal A Ω[A⁄k] 1 = ⊤ := by
    rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k B A).fittingIdeal_eq_map 1]
    obtain ⟨f, hfJ, hfmB⟩ : ∃ f ∈ Jsing, f ∉ mB := by
      by_contra h
      push Not at h
      exact hJmB h
    rw [Ideal.eq_top_iff_one]
    have hu : IsUnit (algebraMap B A f) := IsLocalization.map_units A (⟨f, hfmB⟩ : mB.primeCompl)
    obtain ⟨u, hu_eq⟩ := hu
    have h1 : (1 : A) = (↑u⁻¹ : A) * algebraMap B A f := by
      rw [← hu_eq, Units.inv_mul]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfJ)
  obtain ⟨g, y, hg_mem, hmQ_eq, hIQ_eq, -⟩ :=
    local_lci_smooth_of_fittingIdeal_eq_top hr I m hIm a ha_not hfit_top
  obtain ⟨c, b₀, _, hmQ, hb₀, _⟩ := mvPolynomial_maximal_coordinates m
  obtain ⟨πA, hπA_surj, hπA_comm, hπA_ker⟩ := localization_quotient_surjection (k := k) I m hIm
  -- Gradients of `Sum.elim (algebraMap P Q ∘ g) y` give an invertible `r × r` matrix over `Q`.
  let δ : Fin r → Derivation k Q Q := fun i => (b₀.coord i).compDer (KaehlerDifferential.D k Q)
  have hD : ∀ i j, δ i (algebraMap P Q (MvPolynomial.X j - MvPolynomial.C (c j))) =
      if i = j then 1 else 0 := fun i j => by
    change (b₀.coord i) (KaehlerDifferential.D k Q
      (algebraMap P Q (MvPolynomial.X j - MvPolynomial.C (c j)))) = _
    rw [← hb₀ j]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hgm : ∀ i, algebraMap P Q (g i) ∈ maximalIdeal Q := fun i =>
    hmQ_eq ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hym : ∀ j, y j ∈ maximalIdeal Q := fun j =>
    hmQ_eq ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  have hspan_top := TauCeti.span_residue_apply_eq_top_of_le_span_sup_sq
    (x := fun i => algebraMap P Q (MvPolynomial.X i - MvPolynomial.C (c i))) (D := δ)
    (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hD
    (Sum.forall.2 ⟨hgm, hym⟩) (by
      rw [Set.Sum.elim_range, Ideal.span_union, ← hmQ_eq]
      exact le_sup_left)
  have hcard_sum : Fintype.card (Fin (r - 1) ⊕ Fin 1) = Fintype.card (Fin r) := by
    simp; omega
  have hli_sum : LinearIndependent (ResidueField Q)
      (fun s : Fin (r - 1) ⊕ Fin 1 => fun i : Fin r =>
        residue Q (δ i (Sum.elim (algebraMap P Q ∘ g) y s))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Module.finrank_fintype_fun_eq_card, hcard_sum])
  let eFin : Fin (r - 1) ⊕ Fin 1 ≃ Fin r := finSumFinEquiv.trans (finCongr (by omega))
  let z : Fin r → Q := fun l => Sum.elim (algebraMap P Q ∘ g) y (eFin.symm l)
  let M : Matrix (Fin r) (Fin r) Q := Matrix.of fun l j => δ j (z l)
  have hli_rows : LinearIndependent (ResidueField Q) (fun l : Fin r => (M.map (residue Q)) l) :=
    hli_sum.comp eFin.symm eFin.symm.injective
  have hdet_ne : (M.map (residue Q)).det ≠ 0 := by
    intro h0
    have h0T : (M.map (residue Q))ᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0T
    have hlin : ∑ l : Fin r, v l • (M.map (residue Q)) l = 0 := by
      ext j
      have hj := congrFun hv_mul j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp hli_rows v hlin
    exact hv_ne (funext hv0)
  have hdet_unit : IsUnit M.det := by
    have hdet_eq : residue Q M.det = (M.map (residue Q)).det := RingHom.map_det (residue Q) M
    rw [← hdet_eq] at hdet_ne
    exact IsLocalRing.notMem_maximalIdeal.mp ((IsLocalRing.residue_eq_zero_iff _).not.mp hdet_ne)
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet_unit
  -- Build a `k`-derivation `D_Q : Derivation k Q A` matching `ξ` on `g_0, ..., g_{r-2}`.
  let w : Fin r → A := fun l =>
    match eFin.symm l with
    | Sum.inl j => algebraMap B A (ξ (I.toCotangent ⟨g j, hg_mem j⟩))
    | Sum.inr _ => 0
  let v : Fin r → A := fun j => ∑ l : Fin r, πA (M⁻¹ j l) * w l
  let _ : Algebra Q A := πA.toRingHom.toAlgebra
  have _ : IsScalarTower k Q A := .of_algebraMap_eq fun c => (πA.commutes c).symm
  let D_Q : Derivation k Q A :=
    ∑ j : Fin r, v j • ((Algebra.linearMap Q A).compDer (δ j))
  have hDQ_apply : ∀ x : Q, D_Q x = ∑ j : Fin r, v j * πA (δ j x) := fun x => by
    dsimp only [D_Q]
    induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
      rfl
  have hDQ_g : ∀ j : Fin (r - 1),
      D_Q (algebraMap P Q (g j)) = algebraMap B A (ξ (I.toCotangent ⟨g j, hg_mem j⟩)) := by
    intro j
    rw [hDQ_apply]
    have hzg : algebraMap P Q (g j) = z (eFin (Sum.inl j)) := by
      simp [z]
    rw [hzg]
    have hcalc : ∑ b : Fin r, v b * πA (δ b (z (eFin (Sum.inl j)))) =
        ∑ l : Fin r, πA ((M * M⁻¹) (eFin (Sum.inl j)) l) * w l := by
      simp only [v, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      change πA (M⁻¹ b l) * w l * πA (M (eFin (Sum.inl j)) b) =
        πA (M (eFin (Sum.inl j)) b * M⁻¹ b l) * w l
      rw [map_mul]; ring
    rw [hcalc, hMinv]
    simp only [Matrix.one_apply, apply_ite πA, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [w]
  -- Check `D_Q (algebraMap P Q p) = algebraMap B A (ξ (toCotangent p))` for all `p ∈ I`.
  have hDQ_I : ∀ (p : P) (hp : p ∈ I),
      D_Q (algebraMap P Q p) = algebraMap B A (ξ (I.toCotangent ⟨p, hp⟩)) := by
    intro p hp
    have hpQ : algebraMap P Q p ∈ Ideal.span (Set.range (algebraMap P Q ∘ g)) :=
      hIQ_eq ▸ Ideal.mem_map_of_mem _ hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hpQ
    obtain ⟨cQ, hcQ⟩ := hpQ
    simp only [Function.comp_apply] at hcQ
    have hπA_zero : ∀ f ∈ I, πA (algebraMap P Q f) = 0 := fun f hf => by
      rw [hπA_comm f, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    have hDQ_p : D_Q (algebraMap P Q p) =
        ∑ j : Fin (r - 1), πA (cQ j) * algebraMap B A (ξ (I.toCotangent ⟨g j, hg_mem j⟩)) := by
      rw [← hcQ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [D_Q.leibniz, hDQ_g j]
      change πA (cQ j) * algebraMap B A (ξ (I.toCotangent ⟨g j, hg_mem j⟩)) +
        πA (algebraMap P Q (g j)) * D_Q (cQ j) = _
      rw [hπA_zero (g j) (hg_mem j), zero_mul, add_zero]
    -- Clear denominators of `cQ` in `Q = Localization.AtPrime m`.
    choose pQ hden using fun j => IsLocalization.surj m.primeCompl (cQ j)
    let num : Fin (r - 1) → P := fun j => (pQ j).1
    let den : Fin (r - 1) → m.primeCompl := fun j => (pQ j).2
    let t₀ : m.primeCompl := ∏ j : Fin (r - 1), den j
    let rP : Fin (r - 1) → P := fun j =>
      (∏ l ∈ Finset.univ.erase j, (den l : P)) * num j
    have hQ_eq : algebraMap P Q ((t₀ : P) * p) =
        algebraMap P Q (∑ j : Fin (r - 1), rP j * g j) := by
      rw [map_mul, ← hcQ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← mul_assoc]
      congr 1
      have hprod : (t₀ : P) = (∏ l ∈ Finset.univ.erase j, (den l : P)) * (den j : P) := by
        change (m.primeCompl.subtype t₀) = _
        rw [show t₀ = ∏ l : Fin (r - 1), den l from rfl, map_prod,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        rfl
      rw [hprod, map_mul, mul_assoc, mul_comm (algebraMap P Q (den j : P)), hden j]
      simp [rP, num, map_mul]
    obtain ⟨t₁, ht₁⟩ := IsLocalization.exists_of_eq (M := m.primeCompl) hQ_eq
    have hcot : Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P)) • I.toCotangent ⟨p, hp⟩ =
        ∑ j : Fin (r - 1), Ideal.Quotient.mk I ((t₁ : P) * rP j) •
          I.toCotangent ⟨g j, hg_mem j⟩ := by
      have hsub : (⟨(t₁ : P) * ((t₀ : P) * p), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hp)⟩ :
          I) = ∑ j : Fin (r - 1), ((t₁ : P) * rP j) • (⟨g j, hg_mem j⟩ : I) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul]
        simpa only [Finset.mul_sum, mul_assoc] using ht₁
      have h1 := congrArg I.toCotangent hsub
      rw [map_sum] at h1
      have hL : I.toCotangent ⟨(t₁ : P) * ((t₀ : P) * p),
            Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hp)⟩ =
          Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P)) • I.toCotangent ⟨p, hp⟩ := by
        have : (⟨(t₁ : P) * ((t₀ : P) * p), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hp)⟩ :
            I) = ((t₁ : P) * (t₀ : P)) • (⟨p, hp⟩ : I) := by
          apply Subtype.ext; simp [smul_eq_mul, mul_assoc]
        rw [this, map_smul]; rfl
      rw [hL] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul]; rfl
    have hξ_eq : algebraMap B A (Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P))) *
        algebraMap B A (ξ (I.toCotangent ⟨p, hp⟩)) =
        ∑ j : Fin (r - 1), algebraMap B A (Ideal.Quotient.mk I ((t₁ : P) * rP j)) *
          algebraMap B A (ξ (I.toCotangent ⟨g j, hg_mem j⟩)) := by
      calc algebraMap B A (Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P))) *
            algebraMap B A (ξ (I.toCotangent ⟨p, hp⟩))
          = algebraMap B A (ξ (Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P)) •
              I.toCotangent ⟨p, hp⟩)) := by
            rw [LinearMap.map_smul, smul_eq_mul, map_mul (algebraMap B A)]
        _ = algebraMap B A (ξ (∑ j : Fin (r - 1), Ideal.Quotient.mk I ((t₁ : P) * rP j) •
              I.toCotangent ⟨g j, hg_mem j⟩)) := congrArg (fun x => algebraMap B A (ξ x)) hcot
        _ = _ := by
            rw [map_sum, map_sum]
            exact Finset.sum_congr rfl fun j _ => by
              rw [LinearMap.map_smul, smul_eq_mul, map_mul (algebraMap B A)]
    have hu : IsUnit (algebraMap B A (Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P)))) := by
      have hnot : Ideal.Quotient.mk I ((t₁ : P) * (t₀ : P)) ∉ mB := by
        intro hmem
        have hcomap : mB.comap (Ideal.Quotient.mk I) = m := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm]
        have hmem_m : (t₁ : P) * (t₀ : P) ∈ m := (SetLike.ext_iff.mp hcomap _).mp hmem
        exact (inferInstance : m.IsMaximal).isPrime.mul_notMem t₁.2 t₀.2 hmem_m
      exact IsLocalization.map_units A (⟨_, hnot⟩ : mB.primeCompl)
    apply hu.mul_left_cancel
    rw [hDQ_p, Finset.mul_sum, hξ_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [← hπA_comm, ← hπA_comm, ← map_mul]
    congr 1
    have hprod : (t₀ : P) = (∏ l ∈ Finset.univ.erase j, (den l : P)) * (den j : P) := by
      change (m.primeCompl.subtype t₀) = _
      rw [show t₀ = ∏ l : Fin (r - 1), den l from rfl, map_prod,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      rfl
    rw [map_mul, hprod, map_mul, mul_assoc, mul_assoc,
      mul_comm (algebraMap P Q (den j : P)), hden j]
    simp [rP, num, map_mul, P, Q]
  obtain ⟨s, D, hs_not, hD_eq⟩ := clear_local_derivation_denominators I m hIm ξ D_Q hπA_comm hDQ_I
  exact ⟨s, D, fun hmem => hs_not (hqmB hmem), hD_eq⟩

/-- **Node derivation vanishing**: if `g' ∈ I` satisfies `algebraMap P Q g' ∈ 𝔪_Q²` at a maximal
ideal `m ≥ I` of `P`, then every `k`-derivation `D : Derivation k P (P ⧸ I)` sends `g'` into
`m / I`. -/
theorem derivation_mem_maximalIdeal_of_mem_sq
    {k : Type*} [Field k] {P : Type*} [CommRing P] [Algebra k P]
    (I m : Ideal P) [m.IsMaximal] (hIm : I ≤ m)
    {g' : P} (hg' : g' ∈ I)
    (hsq : algebraMap P (Localization.AtPrime m) g' ∈ maximalIdeal (Localization.AtPrime m) ^ 2)
    (D : Derivation k P (P ⧸ I)) :
    D g' ∈ m.map (Ideal.Quotient.mk I) := by
  let Q := Localization.AtPrime m
  let B := P ⧸ I
  let mB : Ideal B := m.map (Ideal.Quotient.mk I)
  have hmB_prime : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hsq_map : maximalIdeal Q ^ 2 = (m ^ 2).map (algebraMap P Q) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Q, Ideal.map_pow]
  rw [hsq_map, IsLocalization.mem_map_algebraMap_iff m.primeCompl Q] at hsq
  obtain ⟨⟨⟨z, hz⟩, ⟨t, ht⟩⟩, htz⟩ := hsq
  have ht_eq : algebraMap P Q (t * g') = algebraMap P Q z := by
    rw [map_mul, mul_comm]; exact htz
  obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := m.primeCompl) ht_eq
  have hmem_sq : (s : P) * t * g' ∈ m ^ 2 := by
    have : (s : P) * (t * g') = (s : P) * z := hs
    rw [mul_assoc, this]
    exact Ideal.mul_mem_left _ _ hz
  have hD_sq : ∀ w ∈ m ^ 2, D w ∈ mB := by
    intro w hw
    rw [pow_two] at hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro a ha b hb
      rw [D.leibniz]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha))
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb))
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy
  have hprod : D ((s : P) * t * g') ∈ mB := hD_sq _ hmem_sq
  rw [D.leibniz] at hprod
  have hg'0 : Ideal.Quotient.mk I g' = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg'
  change Ideal.Quotient.mk I ((s : P) * t) * D g' + Ideal.Quotient.mk I g' * D ((s : P) * t) ∈ mB
    at hprod
  rw [hg'0, zero_mul, add_zero] at hprod
  rcases hmB_prime.mem_or_mem hprod with hst | hDg'
  · exfalso
    have hst_m : (s : P) * t ∈ m := by
      have hcomap : mB.comap (Ideal.Quotient.mk I) = m := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm]
      exact (SetLike.ext_iff.mp hcomap _).mp hst
    exact (inferInstance : m.IsMaximal).isPrime.mul_notMem s.2 ht hst_m
  · exact hDg'

/-- Generic denominator clearing for a `B`-linear map `M →ₗ[B] Localization.AtPrime mB'` on a
retract `M` of `B^N`: if `toLoc z₀ = 1`, there exists `ζ : M →ₗ[B] B` with `ζ z₀ ∉ mB'`. -/
private theorem clear_retract_denominators
    {B : Type*} [CommRing B] (mB' : Ideal B) [mB'.IsPrime]
    {M : Type*} [AddCommGroup M] [Module B M] {N : ℕ}
    (pMap : (Fin N → B) →ₗ[B] M) (sMap : M →ₗ[B] (Fin N → B))
    (hsMap : pMap.comp sMap = LinearMap.id)
    (toLoc : M →ₗ[B] Localization.AtPrime mB') (z₀ : M) (hz₀ : toLoc z₀ = 1) :
    ∃ ζ : M →ₗ[B] B, ζ z₀ ∉ mB' := by
  classical
  let A := Localization.AtPrime mB'
  choose pB hden using fun j : Fin N =>
    IsLocalization.surj mB'.primeCompl (toLoc (pMap (Pi.single j 1)))
  let num : Fin N → B := fun j => (pB j).1
  let den : Fin N → mB'.primeCompl := fun j => (pB j).2
  let d_m : mB'.primeCompl := ∏ j : Fin N, den j
  let c_m : Fin N → B := fun j => (∏ l ∈ Finset.univ.erase j, (den l : B)) * num j
  let ψ_m : (Fin N → B) →ₗ[B] B := Fintype.linearCombination B c_m
  let ζ_m : M →ₗ[B] B := ψ_m.comp sMap
  have hζ_loc : ∀ z : M,
      algebraMap B A (ζ_m z) = algebraMap B A (d_m : B) * toLoc z := by
    intro z
    have hz_decomp : z = ∑ j : Fin N, sMap z j • pMap (Pi.single j 1) := by
      have hps : pMap (sMap z) = z := LinearMap.congr_fun hsMap z
      conv_lhs => rw [← hps]
      simp_rw [← map_smul]
      rw [← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz_decomp]
    rw [map_sum, Finset.mul_sum]
    change algebraMap B A (∑ j : Fin N, sMap z j * c_m j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Algebra.smul_def]
    have hprod : (d_m : B) = (∏ l ∈ Finset.univ.erase j, (den l : B)) * (den j : B) := by
      change (mB'.primeCompl.subtype d_m) = _
      rw [show d_m = ∏ l : Fin N, den l from rfl, map_prod,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      rfl
    rw [hprod]
    dsimp only [c_m, num, A]
    rw [map_mul, map_mul, map_mul, ← hden j]
    ring
  refine ⟨ζ_m, fun hmem => ?_⟩
  have h1 := hζ_loc z₀
  rw [hz₀, mul_one] at h1
  have hmemA : algebraMap B A (d_m : B) ∈ maximalIdeal A := by
    rw [← h1, ← IsLocalization.AtPrime.map_eq_maximalIdeal mB' A]
    exact Ideal.mem_map_of_mem _ hmem
  exact IsLocalRing.notMem_maximalIdeal.mpr (IsLocalization.map_units A d_m) hmemA

/-- Given a weakly regular sequence `G` of length `d + 1` generating `I₀ · Q` in
`Q = Localization.AtPrime m` whose last entry is the image of `g' ∈ I₀`, construct a `B`-linear
map `I₀.Cotangent →ₗ[B] Localization.AtPrime mB'` sending `toCotangent g'` to `1`. -/
private theorem exists_cotangent_loc_eval_one
    {k : Type*} [Field k] {r : ℕ}
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    {d : ℕ} (G : Fin (d + 1) → Localization.AtPrime m)
    (hIQ_span : I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)) =
      Ideal.span (Set.range G))
    (hG_reg : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime m) (List.ofFn G))
    (g' : MvPolynomial (Fin r) k) (hg'_mem : g' ∈ I₀)
    (hg'_eq : algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' = G (Fin.last d)) :
    let mB' := m.map (Ideal.Quotient.mk I₀)
    have _ : mB'.IsMaximal := isMaximal_map_mk hIm
    ∃ toLocCot : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] Localization.AtPrime mB',
      toLocCot (I₀.toCotangent ⟨g', hg'_mem⟩) = 1 := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I₀
  let mB' : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have _ : mB'.IsMaximal := isMaximal_map_mk hIm
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB'
  let IQ := I₀.map (algebraMap P Q)
  let bCot := cotangentBasisOfIsWeaklyRegular hIQ_span hG_reg
  obtain ⟨πA, hπA_surj, hπA_comm, hπA_ker⟩ := localization_quotient_surjection (k := k) I₀ m hIm
  let eQA : (Q ⧸ IQ) ≃+* A :=
    (Ideal.quotientEquivAlgOfEq k hπA_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hπA_surj)
  have heQA_mk : ∀ q : Q, eQA (Ideal.Quotient.mk IQ q) = πA q := fun _ => rfl
  let algPQ : P →ₐ[k] Q := IsScalarTower.toAlgHom k P Q
  have hI₀_le : I₀ ≤ IQ.comap algPQ := fun _ hx =>
    Ideal.mem_map_of_mem (algebraMap P Q) hx
  let mapCot : I₀.Cotangent →ₗ[k] IQ.Cotangent :=
    Ideal.mapCotangent I₀ IQ algPQ hI₀_le
  let toLocCot : I₀.Cotangent →ₗ[B] A :=
    { toFun := fun z => eQA (bCot.coord (Fin.last d) (mapCot z))
      map_add' := fun z₁ z₂ => by
        rw [mapCot.map_add, (bCot.coord (Fin.last d)).map_add, map_add eQA]
      map_smul' := fun b z => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [RingHom.id_apply]
        have hsm : mapCot (Ideal.Quotient.mk I₀ p • z) =
            Ideal.Quotient.mk IQ (algebraMap P Q p) • mapCot z := by
          obtain ⟨x, rfl⟩ := I₀.toCotangent_surjective z
          change IQ.toCotangent ⟨algPQ (p * x.1), _⟩ =
            Ideal.Quotient.mk IQ (algebraMap P Q p) • IQ.toCotangent ⟨algPQ x.1, _⟩
          have hsub : (⟨algPQ (p * x.1), hI₀_le (Ideal.mul_mem_left _ p x.2)⟩ : IQ) =
              (algebraMap P Q p : Q) • (⟨algPQ x.1, hI₀_le x.2⟩ : IQ) :=
            Subtype.ext (map_mul (algebraMap P Q) p x.1)
          exact (congrArg IQ.toCotangent hsub).trans (by rw [map_smul]; rfl)
        rw [hsm, (bCot.coord (Fin.last d)).map_smul, smul_eq_mul, map_mul eQA,
          heQA_mk, hπA_comm p]
        generalize eQA (bCot.coord (Fin.last d) (mapCot z)) = a
        exact (Algebra.smul_def (Ideal.Quotient.mk I₀ p) a).symm }
  refine ⟨toLocCot, ?_⟩
  change eQA (bCot.coord (Fin.last d) (IQ.toCotangent ⟨algPQ g', hI₀_le hg'_mem⟩)) = 1
  have hmk : bCot (Fin.last d) =
      IQ.toCotangent ⟨G (Fin.last d),
        hIQ_span.ge (Ideal.subset_span ⟨Fin.last d, rfl⟩)⟩ :=
    cotangentBasisOfIsWeaklyRegular_apply hIQ_span hG_reg (Fin.last d)
  have hlast : IQ.toCotangent ⟨algPQ g', hI₀_le hg'_mem⟩ = bCot (Fin.last d) := by
    rw [hmk]
    exact congrArg IQ.toCotangent (Subtype.ext hg'_eq)
  rw [hlast, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_one]

/-- Single-node smoothing normal section: at a singular maximal ideal `mB` of `P ⧸ I₀`,
build `g' ∈ I₀` with `g' ∈ 𝔪_Q²` (cleared to `s * g' ∈ m²`) and a `B`-linear
map `I₀.Cotangent →ₗ[B] B` evaluating outside `mB` on `g'`. -/
private theorem exists_single_node_smoothing_section
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (hsyn : ∀ (p : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) [p.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I₀, a ∉ p ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a))
    [hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
          Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1)]
    {N : ℕ}
    (pMap : (Fin N → MvPolynomial (Fin r) k ⧸ I₀) →ₗ[MvPolynomial (Fin r) k ⧸ I₀] I₀.Cotangent)
    (sMap : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] (Fin N → MvPolynomial (Fin r) k ⧸ I₀))
    (hsMap : pMap.comp sMap = LinearMap.id)
    (mB : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) (hmB_max : mB.IsMaximal)
    (hJmB : fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
      Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1 ≤ mB) :
    ∃ (g' : MvPolynomial (Fin r) k) (hg' : g' ∈ I₀)
      (ζm : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] (MvPolynomial (Fin r) k ⧸ I₀)),
      (∃ s : MvPolynomial (Fin r) k, s ∉ mB.comap (Ideal.Quotient.mk I₀) ∧
        s * g' ∈ mB.comap (Ideal.Quotient.mk I₀) ^ 2) ∧
      ζm (I₀.toCotangent ⟨g', hg'⟩) ∉ mB := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I₀
  let Jsing := fittingIdeal B Ω[B⁄k] 1
  let m : Ideal P := mB.comap (Ideal.Quotient.mk I₀)
  have _ : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIm : I₀ ≤ m := fun x hx => by
    change Ideal.Quotient.mk I₀ x ∈ mB
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact zero_mem mB
  have hm_map : m.map (Ideal.Quotient.mk I₀) = mB :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective mB
  let mB' : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have _ : mB'.IsMaximal := isMaximal_map_mk hIm
  have hJmB' : Jsing ≤ mB' := by rwa [show mB' = mB from hm_map]
  let Q := Localization.AtPrime m
  let A := Localization.AtPrime mB'
  obtain ⟨a, ha_not, hSyn_a⟩ := hsyn mB'
  have _ := hSyn_a
  have hfit_ne : fittingIdeal A Ω[A⁄k] 1 ≠ ⊤ := by
    rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k B A).fittingIdeal_eq_map 1]
    intro htop
    rw [Ideal.eq_top_iff_one, IsLocalization.mem_map_algebraMap_iff mB'.primeCompl A] at htop
    obtain ⟨⟨⟨x, hx⟩, ⟨t, ht⟩⟩, hxt⟩ := htop
    obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := mB'.primeCompl)
      (show algebraMap B A t = algebraMap B A x by simpa using hxt)
    have hmem : (u : B) * t ∈ mB' := by rw [hu]; exact Ideal.mul_mem_left _ _ (hJmB' hx)
    exact (inferInstance : mB'.IsMaximal).isPrime.mul_notMem u.2 ht hmem
  obtain ⟨g, g', y, hg_mem, hg'_mem, hmQ_eq, hg'_sq, hIQ_eq, hreg_loc, -⟩ :=
    local_lci_node_of_fittingIdeal_ne_top hr I₀ m hIm a ha_not hfit_ne
  have hg'_msq : algebraMap P Q g' ∈ maximalIdeal Q ^ 2 :=
    Ideal.pow_right_mono (hmQ_eq ▸ le_sup_right) 2 hg'_sq
  have hg'_clear : ∃ s : P, s ∉ m ∧ s * g' ∈ m ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Q, ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff m.primeCompl Q] at hg'_msq
    obtain ⟨⟨⟨z, hz⟩, ⟨t, ht⟩⟩, htz⟩ := hg'_msq
    obtain ⟨w, hw⟩ := IsLocalization.exists_of_eq (M := m.primeCompl)
      (show algebraMap P Q (t * g') = algebraMap P Q z by rw [map_mul, mul_comm]; exact htz)
    refine ⟨(w : P) * t, (inferInstance : m.IsMaximal).isPrime.mul_notMem w.2 ht, ?_⟩
    rw [mul_assoc, hw]
    exact Ideal.mul_mem_left _ _ hz
  let G : Fin ((r - 2) + 1) → Q := Fin.snoc (algebraMap P Q ∘ g) (algebraMap P Q g')
  have hG_list : List.ofFn G =
      List.ofFn (algebraMap P Q ∘ g) ++ [algebraMap P Q g'] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    rw [List.getElem_ofFn]
    by_cases hlt : i < r - 2
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      have hi' : i < r - 2 + 1 := by omega
      exact (congrArg G (show (⟨i, hi'⟩ : Fin (r - 2 + 1)) = (⟨i, hlt⟩ : Fin (r - 2)).castSucc
        from rfl)).trans (Fin.snoc_castSucc _ _ _)
    · have heq : i = r - 2 := by simp at hi₁; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      change G (Fin.last (r - 2)) = _
      simp [G]
  have hIQ_span : I₀.map (algebraMap P Q) = Ideal.span (Set.range G) := by
    rw [hIQ_eq, ← Ideal.span_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, by simp [G, P, Q]⟩
      · exact ⟨Fin.last (r - 2), by simp [G, P, Q]⟩
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact Or.inr (by simp [G, P, Q])
      · intro j; exact Or.inl ⟨j, by simp [G, P, Q]⟩
  have hG_reg : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn G) := by
    rwa [hG_list]
  obtain ⟨toLocCot, htoLoc_g'⟩ :=
    exists_cotangent_loc_eval_one I₀ m hIm G hIQ_span hG_reg g' hg'_mem (by simp [G, P, Q])
  obtain ⟨ζ_m, hζ_not⟩ :=
    clear_retract_denominators mB' pMap sMap hsMap toLocCot (I₀.toCotangent ⟨g', hg'_mem⟩) htoLoc_g'
  exact ⟨g', hg'_mem, ζ_m, hg'_clear, hm_map ▸ hζ_not⟩

/-- **Local smoothing normal section across all nodes**: on an affine nodal chart `B₀ = P ⧸ I₀`
(`2 ≤ r`), there exists `ζ : I₀.Cotangent →ₗ[B₀] B₀` such that at every singular maximal ideal
`m ≥ I₀`, some `g' ∈ I₀` with `g' ∈ 𝔪_Q²` has `ζ (I₀.toCotangent ⟨g', _⟩) ∉ mB`. -/
theorem exists_local_nodal_smoothing_section
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (hsyn : ∀ (p : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) [p.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I₀, a ∉ p ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a))
    [hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
          Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1)]
    (hloc : IsLocallyRegularIdeal I₀) :
    ∃ ζ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] (MvPolynomial (Fin r) k ⧸ I₀),
      ∀ (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal], I₀ ≤ m →
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀) Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1 ≤
            m.map (Ideal.Quotient.mk I₀) →
          ∃ (g' : MvPolynomial (Fin r) k) (hg' : g' ∈ I₀),
            algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' ∈
              maximalIdeal (Localization.AtPrime m) ^ 2 ∧
            ζ (I₀.toCotangent ⟨g', hg'⟩) ∉ m.map (Ideal.Quotient.mk I₀) := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I₀
  let Jsing := fittingIdeal B Ω[B⁄k] 1
  -- Projective finite retraction `s : I₀.Cotangent →ₗ[B] (Fin N → B)`, `p ∘ s = id`.
  have _ : Module.Projective B I₀.Cotangent := projective_cotangent_of_isLocallyRegular hloc
  have _ : Module.Finite B I₀.Cotangent := by
    have _ : Module.Finite P I₀ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I₀)
    have _ : Module.Finite P I₀.Cotangent := Module.Finite.of_surjective I₀.toCotangent
      I₀.toCotangent_surjective
    exact Module.Finite.of_restrictScalars_finite P B I₀.Cotangent
  obtain ⟨N, vgen, hvgen⟩ := Module.Finite.exists_fin (R := B) (M := I₀.Cotangent)
  let pMap : (Fin N → B) →ₗ[B] I₀.Cotangent :=
    Fintype.linearCombination B vgen
  have hpMap_surj : Function.Surjective pMap := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvgen]
  obtain ⟨sMap, hsMap⟩ := Module.projective_lifting_property pMap LinearMap.id hpMap_surj
  -- Finiteness of the set of singular maximal ideals of `B`.
  let Ssing := B ⧸ Jsing
  have _ : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k I₀) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k Ssing := Algebra.FiniteType.of_surjective
    ((Ideal.Quotient.mkₐ k Jsing).comp (Ideal.Quotient.mkₐ k I₀))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  have _ : Module.Finite k Ssing := Algebra.FormallyUnramified.finite_of_free k Ssing
  have _ : IsArtinianRing Ssing := IsArtinianRing.of_finite k Ssing
  let SingSet : Set (Ideal B) := {mB : Ideal B | mB.IsMaximal ∧ Jsing ≤ mB}
  have hSing_fin : SingSet.Finite := by
    have hfinS : {M : Ideal Ssing | M.IsMaximal}.Finite :=
      IsArtinianRing.setOfPred_isMaximal_finite Ssing
    have hsub : SingSet ⊆ (Ideal.comap (Ideal.Quotient.mk Jsing)) ''
        {M : Ideal Ssing | M.IsMaximal} := by
      rintro mB ⟨hmB_max, hJmB⟩
      refine ⟨mB.map (Ideal.Quotient.mk Jsing), ?_, ?_⟩
      · exact isMaximal_map_mk hJmB
      · rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJmB]
    exact (hfinS.image _).subset hsub
  -- At each singular maximal ideal `mB ∈ SingSet`, build `(g', ζ_mB)` with `ζ_mB(g') ∉ mB`.
  have hpoint : ∀ mB ∈ SingSet,
      ∃ (g' : P) (hg' : g' ∈ I₀) (ζm : I₀.Cotangent →ₗ[B] B),
        (∃ s : P, s ∉ mB.comap (Ideal.Quotient.mk I₀) ∧
          s * g' ∈ mB.comap (Ideal.Quotient.mk I₀) ^ 2) ∧
        ζm (I₀.toCotangent ⟨g', hg'⟩) ∉ mB :=
    fun mB ⟨hmB_max, hJmB⟩ =>
      exists_single_node_smoothing_section hr I₀ hsyn pMap sMap hsMap mB hmB_max hJmB
  -- Combine across the finitely many singular maximal ideals via pairwise comaximal separators.
  let F := hSing_fin.toFinset
  choose g'F hg'F ζF hsqF hnotF using fun x : F => hpoint x.1 (hSing_fin.mem_toFinset.mp x.2)
  have hsep : ∀ x : F, ∃ e : B, e ∉ x.1 ∧ ∀ y : F, y ≠ x → e ∈ y.1 := by
    intro x
    have hx_max : x.1.IsMaximal := (hSing_fin.mem_toFinset.mp x.2).1
    have hex : ∀ y ∈ F.attach.erase x, ∃ a : B, a ∈ y.1 ∧ a ∉ x.1 := by
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hy_max : y.1.IsMaximal := (hSing_fin.mem_toFinset.mp y.2).1
      by_contra hall
      push Not at hall
      exact hyx (Subtype.ext (hy_max.eq_of_le hx_max.ne_top hall))
    choose aSep ha_mem ha_not using hex
    refine ⟨∏ y ∈ (F.attach.erase x).attach, aSep y.1 y.2, ?_, ?_⟩
    · intro hmem
      have hx_prime : x.1.IsPrime := hx_max.isPrime
      obtain ⟨y, -, hy_in⟩ := hx_prime.prod_mem_iff.mp hmem
      exact ha_not y.1 y.2 hy_in
    · intro y hyx
      have hy_mem : y ∈ F.attach.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_attach F y⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨y, hy_mem⟩)]
      exact Ideal.mul_mem_right _ _ (ha_mem y hy_mem)
  choose eF heF_not heF_mem using hsep
  refine ⟨∑ x ∈ F.attach, eF x • ζF x, ?_⟩
  intro m hm_max hIm hJmB
  let mB : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have hmB_max : mB.IsMaximal := isMaximal_map_mk hIm
  have hmB_in : mB ∈ F := hSing_fin.mem_toFinset.mpr ⟨hmB_max, hJmB⟩
  let x : F := ⟨mB, hmB_in⟩
  have hm_eq : mB.comap (Ideal.Quotient.mk I₀) = m := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm]
  refine ⟨g'F x, hg'F x, ?_, ?_⟩
  · obtain ⟨s, hs_not, hs_sq⟩ := hsqF x
    rw [hm_eq] at hs_not hs_sq
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m), ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)]
    exact ⟨⟨⟨s * g'F x, hs_sq⟩, ⟨s, hs_not⟩⟩, by rw [map_mul, mul_comm]⟩
  · rw [LinearMap.coe_sum, Finset.sum_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach F x)]
    have hrest : (∑ y ∈ F.attach.erase x, (eF y • ζF y) (I₀.toCotangent ⟨g'F x, hg'F x⟩)) ∈ mB :=
      Ideal.sum_mem _ fun y hy => Ideal.mul_mem_right _ _
        (heF_mem y x (Finset.mem_erase.mp hy).1.symm)
    intro hsum
    have hterm : eF x * ζF x (I₀.toCotangent ⟨g'F x, hg'F x⟩) ∈ mB := by
      have hsub := Ideal.sub_mem mB hsum hrest
      simpa only [add_sub_cancel_right, LinearMap.smul_apply, smul_eq_mul] using hsub
    rcases hmB_max.isPrime.mem_or_mem hterm with h1 | h2
    · exact heF_not x h1
    · exact hnotF x h2

/-- **Presentation invariance of the smoothing condition at a node**: if
`ξ₀ : I₀.Cotangent →ₗ[B₀] B₀` does not vanish modulo `mB` on *some* `g' ∈ I₀` with `g' ∈ 𝔪_Q²`,
then it does not vanish modulo `mB` on the quadratic equation `g''` of *any* local LCI nodal
presentation `𝔪_Q = (g) + (y)`, `I₀ Q = (g) + (g'')`, `g'' ∈ 𝔪_Q²`. -/
theorem nodal_smoothing_invariant_of_local_node_presentation
    {k : Type*} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    (I₀ : Ideal (MvPolynomial (Fin r) k))
    (m : Ideal (MvPolynomial (Fin r) k)) [m.IsMaximal] (hIm : I₀ ≤ m)
    (ξ₀ : I₀.Cotangent →ₗ[MvPolynomial (Fin r) k ⧸ I₀] (MvPolynomial (Fin r) k ⧸ I₀))
    {g' : MvPolynomial (Fin r) k} (hg' : g' ∈ I₀)
    (hg'_sq : algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g' ∈
      maximalIdeal (Localization.AtPrime m) ^ 2)
    (hξ_ne : ξ₀ (I₀.toCotangent ⟨g', hg'⟩) ∉ m.map (Ideal.Quotient.mk I₀))
    {g : Fin (r - 2) → MvPolynomial (Fin r) k} {g'' : MvPolynomial (Fin r) k}
    {y : Fin 2 → Localization.AtPrime m}
    (hg_mem : ∀ j, g j ∈ I₀) (hg''_mem : g'' ∈ I₀)
    (hmQ_eq : maximalIdeal (Localization.AtPrime m) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
        Ideal.span (Set.range y))
    (hg''_sq : algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g'' ∈
      maximalIdeal (Localization.AtPrime m) ^ 2)
    (hIQ_eq : I₀.map (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m)) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) ∘ g)) ⊔
        Ideal.span {algebraMap (MvPolynomial (Fin r) k) (Localization.AtPrime m) g''}) :
    ξ₀ (I₀.toCotangent ⟨g'', hg''_mem⟩) ∉ m.map (Ideal.Quotient.mk I₀) := by
  classical
  let P := MvPolynomial (Fin r) k
  let B := P ⧸ I₀
  let mB : Ideal B := m.map (Ideal.Quotient.mk I₀)
  have hmB_prime : mB.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  let Q := Localization.AtPrime m
  -- Write `algebraMap P Q g' = ∑ j, cQ j * g_j + c' * g''` in `Q`.
  have hg'_in : algebraMap P Q g' ∈
      Ideal.span (Set.range (algebraMap P Q ∘ g)) ⊔ Ideal.span {algebraMap P Q g''} :=
    hIQ_eq ▸ Ideal.mem_map_of_mem _ hg'
  rw [Submodule.mem_sup] at hg'_in
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum_u⟩ := hg'_in
  rw [Ideal.mem_span_range_iff_exists_fun] at hu₁
  obtain ⟨cQ, rfl⟩ := hu₁
  rw [Ideal.mem_span_singleton] at hu₂
  obtain ⟨c', rfl⟩ := hu₂
  simp only [Function.comp_apply] at hsum_u
  -- Every `cQ j` lies in `maximalIdeal Q` by linear independence of the gradients of `(g, y)`.
  have hsum_sq : ∑ j : Fin (r - 2), cQ j * algebraMap P Q (g j) ∈ maximalIdeal Q ^ 2 := by
    have h1 : ∑ j : Fin (r - 2), cQ j * algebraMap P Q (g j) =
        algebraMap P Q g' - algebraMap P Q g'' * c' := by
      linear_combination hsum_u
    rw [h1]
    exact Ideal.sub_mem _ hg'_sq (Ideal.mul_mem_right _ _ hg''_sq)
  obtain ⟨c, b₀, _, hmQ, hb₀, _⟩ := mvPolynomial_maximal_coordinates m
  let δ : Fin r → Derivation k Q Q := fun i => (b₀.coord i).compDer (KaehlerDifferential.D k Q)
  have hD : ∀ i j, δ i (algebraMap P Q (MvPolynomial.X j - MvPolynomial.C (c j))) =
      if i = j then 1 else 0 := fun i j => by
    change (b₀.coord i) (KaehlerDifferential.D k Q
      (algebraMap P Q (MvPolynomial.X j - MvPolynomial.C (c j)))) = _
    rw [← hb₀ j]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hgm : ∀ i, algebraMap P Q (g i) ∈ maximalIdeal Q := fun i =>
    hmQ_eq ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hym : ∀ j, y j ∈ maximalIdeal Q := fun j =>
    hmQ_eq ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  have hspan_top := TauCeti.span_residue_apply_eq_top_of_le_span_sup_sq
    (x := fun i => algebraMap P Q (MvPolynomial.X i - MvPolynomial.C (c i))) (D := δ)
    (fun i => hmQ ▸ Ideal.subset_span ⟨i, rfl⟩) hD
    (Sum.forall.2 ⟨hgm, hym⟩) (by
      rw [Set.Sum.elim_range, Ideal.span_union, ← hmQ_eq]
      exact le_sup_left)
  have hcard_sum : Fintype.card (Fin (r - 2) ⊕ Fin 2) = Fintype.card (Fin r) := by
    simp; omega
  have hli_sum : LinearIndependent (ResidueField Q)
      (fun s : Fin (r - 2) ⊕ Fin 2 => fun i : Fin r =>
        residue Q (δ i (Sum.elim (algebraMap P Q ∘ g) y s))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Module.finrank_fintype_fun_eq_card, hcard_sum])
  have hcQ_mem : ∀ j : Fin (r - 2), cQ j ∈ maximalIdeal Q := by
    have hgrad0 : (fun l => residue Q (δ l (∑ j, cQ j * algebraMap P Q (g j)))) = 0 :=
      TauCeti.residue_apply_eq_zero_of_mem_sq hsum_sq
    rw [TauCeti.residue_apply_sum_mul cQ hgm] at hgrad0
    have hli_g := hli_sum.comp Sum.inl Sum.inl_injective
    intro j
    exact (IsLocalRing.residue_eq_zero_iff _).mp
      (Fintype.linearIndependent_iff.mp hli_g (fun l => residue Q (cQ l)) hgrad0 j)
  -- Clear denominators of `cQ` and `c'` in `Q = Localization.AtPrime m`.
  choose pQ hden using fun j => IsLocalization.surj m.primeCompl (cQ j)
  let num : Fin (r - 2) → P := fun j => (pQ j).1
  let den : Fin (r - 2) → m.primeCompl := fun j => (pQ j).2
  obtain ⟨⟨num', den'⟩, hden'⟩ := IsLocalization.surj m.primeCompl c'
  let t₀ : m.primeCompl := den' * ∏ j : Fin (r - 2), den j
  let rP : Fin (r - 2) → P := fun j =>
    (den' : P) * (∏ l ∈ Finset.univ.erase j, (den l : P)) * num j
  let r' : P := (∏ j : Fin (r - 2), (den j : P)) * num'
  have hrP_mem : ∀ j, rP j ∈ m := fun j => by
    have hmemQ : algebraMap P Q (rP j) ∈ maximalIdeal Q := by
      have : algebraMap P Q (rP j) = algebraMap P Q ((den' : P) *
          (∏ l ∈ Finset.univ.erase j, (den l : P)) * (den j : P)) * cQ j := by
        have hdj : cQ j * algebraMap P Q (den j : P) = algebraMap P Q (num j) := hden j
        simp only [rP, map_mul, ← hdj]
        ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (hcQ_mem j)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Q,
      IsLocalization.mem_map_algebraMap_iff m.primeCompl Q] at hmemQ
    obtain ⟨⟨⟨z, hz⟩, ⟨s, hs⟩⟩, hsz⟩ := hmemQ
    obtain ⟨w, hw⟩ := IsLocalization.exists_of_eq (M := m.primeCompl)
      (show algebraMap P Q (s * rP j) = algebraMap P Q z by rw [map_mul, mul_comm]; exact hsz)
    have hprod : ((w : P) * s) * rP j ∈ m := by
      rw [mul_assoc, hw]; exact Ideal.mul_mem_left _ _ hz
    rcases (inferInstance : m.IsMaximal).isPrime.mem_or_mem hprod with hws | hrj
    · exact False.elim ((inferInstance : m.IsMaximal).isPrime.mul_notMem w.2 hs hws)
    · exact hrj
  have hQ_eq : algebraMap P Q ((t₀ : P) * g') =
      algebraMap P Q ((∑ j : Fin (r - 2), rP j * g j) + r' * g'') := by
    rw [map_mul, ← hsum_u, mul_add, Finset.mul_sum, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← mul_assoc]
      congr 1
      have hdj : cQ j * algebraMap P Q (den j : P) = algebraMap P Q (num j) := hden j
      have hprod : (t₀ : P) = (den' : P) * (∏ l ∈ Finset.univ.erase j, (den l : P)) *
          (den j : P) := by
        change (m.primeCompl.subtype t₀) = _
        rw [show t₀ = den' * ∏ l : Fin (r - 2), den l from rfl, map_mul, map_prod,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc]
        rfl
      rw [hprod, map_mul, mul_assoc, mul_comm (algebraMap P Q (den j : P)), hdj]
      simp [rP, map_mul]
    · rw [map_mul, mul_comm (algebraMap P Q g''), ← mul_assoc]
      congr 1
      have hprod' : (t₀ : P) = (∏ j : Fin (r - 2), (den j : P)) * (den' : P) := by
        change (m.primeCompl.subtype t₀) = _
        rw [show t₀ = den' * ∏ l : Fin (r - 2), den l from rfl, map_mul, map_prod, mul_comm]
        rfl
      have hden'' : c' * algebraMap P Q (den' : P) = algebraMap P Q num' := hden'
      rw [hprod', map_mul, mul_assoc, mul_comm (algebraMap P Q (den' : P)), hden'']
      simp [r', map_mul]
  obtain ⟨t₁, ht₁⟩ := IsLocalization.exists_of_eq (M := m.primeCompl) hQ_eq
  have hcot : Ideal.Quotient.mk I₀ ((t₁ : P) * (t₀ : P)) • I₀.toCotangent ⟨g', hg'⟩ =
      (∑ j : Fin (r - 2), Ideal.Quotient.mk I₀ ((t₁ : P) * rP j) •
        I₀.toCotangent ⟨g j, hg_mem j⟩) +
      Ideal.Quotient.mk I₀ ((t₁ : P) * r') • I₀.toCotangent ⟨g'', hg''_mem⟩ := by
    have hsub : (⟨(t₁ : P) * ((t₀ : P) * g'), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hg')⟩ :
        I₀) = (∑ j : Fin (r - 2), ((t₁ : P) * rP j) • (⟨g j, hg_mem j⟩ : I₀)) +
          ((t₁ : P) * r') • (⟨g'', hg''_mem⟩ : I₀) := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, smul_eq_mul]
      simpa only [mul_add, Finset.mul_sum, mul_assoc] using ht₁
    have h1 := congrArg I₀.toCotangent hsub
    rw [map_add, map_sum] at h1
    have hL : I₀.toCotangent ⟨(t₁ : P) * ((t₀ : P) * g'),
          Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hg')⟩ =
        Ideal.Quotient.mk I₀ ((t₁ : P) * (t₀ : P)) • I₀.toCotangent ⟨g', hg'⟩ := by
      have : (⟨(t₁ : P) * ((t₀ : P) * g'), Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hg')⟩ :
          I₀) = ((t₁ : P) * (t₀ : P)) • (⟨g', hg'⟩ : I₀) := by
        apply Subtype.ext; simp [smul_eq_mul, mul_assoc]
      rw [this, map_smul]; rfl
    rw [hL] at h1
    refine h1.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl)
      (by rw [map_smul]; rfl))
  have hξ := congrArg ξ₀ hcot
  rw [map_smul, map_add, map_sum, map_smul] at hξ
  intro hξ''_mem
  have hsum_mem : (∑ j : Fin (r - 2), Ideal.Quotient.mk I₀ ((t₁ : P) * rP j) *
      ξ₀ (I₀.toCotangent ⟨g j, hg_mem j⟩)) ∈ mB :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (hrP_mem j)))
  have hterm_mem :
      Ideal.Quotient.mk I₀ ((t₁ : P) * r') * ξ₀ (I₀.toCotangent ⟨g'', hg''_mem⟩) ∈ mB :=
    Ideal.mul_mem_left _ _ hξ''_mem
  have hL_mem :
      Ideal.Quotient.mk I₀ ((t₁ : P) * (t₀ : P)) * ξ₀ (I₀.toCotangent ⟨g', hg'⟩) ∈ mB := by
    have hξ' : Ideal.Quotient.mk I₀ ((t₁ : P) * (t₀ : P)) * ξ₀ (I₀.toCotangent ⟨g', hg'⟩) =
        (∑ j : Fin (r - 2), Ideal.Quotient.mk I₀ ((t₁ : P) * rP j) *
          ξ₀ (I₀.toCotangent ⟨g j, hg_mem j⟩)) +
        Ideal.Quotient.mk I₀ ((t₁ : P) * r') * ξ₀ (I₀.toCotangent ⟨g'', hg''_mem⟩) := by
      simpa [smul_eq_mul, map_smul] using hξ
    rw [hξ']
    exact Ideal.add_mem _ hsum_mem hterm_mem
  rcases hmB_prime.mem_or_mem hL_mem with ht_mem | hξ_mem
  · have hcomap : mB.comap (Ideal.Quotient.mk I₀) = m := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIm]
    have hmem_m : (t₁ : P) * (t₀ : P) ∈ m := (SetLike.ext_iff.mp hcomap _).mp ht_mem
    exact (inferInstance : m.IsMaximal).isPrime.mul_notMem t₁.2 t₀.2 hmem_m
  · exact hξ_ne hξ_mem

end AlgebraicLifting

end TauCeti.AlgebraicGeometry.BrillNoetherModuli
