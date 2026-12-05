module

public import PaperLib.NumberTheory.Iwasawa.OutsideDivisors

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Tactic.Linarith
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Outside-S Ideal-Class Cokernels and Prime-Primary Divisor Cohomology

Building on outside-$S$ decomposition stabilizers and divisor coinduction, this module constructs
the discrete
ideal-class cokernel $Q_{\mathrm{cl}, S}(F) = D_{\notin S}(F_S) / Q_S(F)$ of the outside-$S$
divisor embedding, proves that $Q_{\mathrm{cl}, S}(F)$ is a torsion abelian group on which
multiplication by $\ell$ is bijective whenever $S \supseteq S_\ell$, establishes the Shapiro
low-degree cohomology of $D_{\notin S}(F_S)$, and deduces that
$H^1_{\mathrm{cont}}(G_{F, S}, Q_S(F))[\ell^\infty] = 0$ while
$H^2_{\mathrm{cont}}(G_{F, S}, Q_S(F))[\ell^k] \xrightarrow{\sim}
H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))[\ell^k]$ for every $k \in \mathbb{N}$.

## Main declarations

* `Iwasawa.sClosureClassCoker`, `Iwasawa.sClosureClassCokerShortExact`: the discrete ideal-class
  cokernel $Q_{\mathrm{cl}, S}(F)$ and short exact sequence
  $0 \to Q_S(F) \to D_{\notin S}(F_S) \to Q_{\mathrm{cl}, S}(F) \to 0$.
* `Iwasawa.subsingleton_h1_outsideDivisorModule`, `Iwasawa.outsideDivisorH2Equiv`: vanishing of
  $H^1_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$ and Shapiro decomposition of
  $H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$.
* `Iwasawa.bijective_ell_nsmul_sClosureClassCoker`: bijectivity of multiplication by $\ell$ on
  $Q_{\mathrm{cl}, S}(F)$ when $S \supseteq S_\ell$.
* `Iwasawa.pow_nsmul_h1_sClosureQuotient_eq_zero`: vanishing of $\ell$-primary torsion in
  $H^1_{\mathrm{cont}}(G_{F, S}, Q_S(F))$.
* `Iwasawa.sClosureQuotientH2_to_outsideDivisor_injective_on_pPrimary`,
  `Iwasawa.exists_sClosureQuotientH2_of_outsideDivisor_pPrimary`: $\ell^k$-torsion bijection
  between $H^2_{\mathrm{cont}}(G_{F, S}, Q_S(F))$ and
  $H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$.

-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ContCohomology
open scoped NumberField Pointwise Topology nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa

universe u

theorem stable_range_sClosureToDivisorHom (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (g : unramifiedOutsideGaloisGroup F S)
    (d : outsideDivisorModule F S)
    (hd : d ∈ (sClosureToDivisorHom F S).toAddMonoidHom.range) :
    g • d ∈ (sClosureToDivisorHom F S).toAddMonoidHom.range := by
  obtain ⟨q, rfl⟩ := hd
  exact ⟨g • q, (sClosureToDivisorHom F S).map_smul g q⟩

/-- Discrete ideal-class cokernel $Q_{\mathrm{cl}, S}(F) := D_{\notin S}(F_S) / Q_S(F)$. -/
@[scoped ext]
structure sClosureClassCoker (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : Type u where
  /-- Underlying additive coset in $D_{\notin S}(F_S) / Q_S(F)$. -/
  toQuot : outsideDivisorModule F S ⧸ (sClosureToDivisorHom F S).toAddMonoidHom.range

namespace sClosureClassCoker

variable {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}

/-- Additive commutative group structure on `sClosureClassCoker F S`. -/
scoped instance instAddCommGroup : AddCommGroup (sClosureClassCoker F S) :=
  Equiv.addCommGroup ⟨toQuot, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[scoped simp] theorem toQuot_zero : (0 : sClosureClassCoker F S).toQuot = 0 := rfl

@[scoped simp]
theorem toQuot_add (x y : sClosureClassCoker F S) : (x + y).toQuot = x.toQuot + y.toQuot := rfl

@[scoped simp] theorem toQuot_neg (x : sClosureClassCoker F S) : (-x).toQuot = -x.toQuot := rfl

@[scoped simp]
theorem toQuot_nsmul (k : ℕ) (x : sClosureClassCoker F S) :
    (k • x).toQuot = k • x.toQuot :=
  map_nsmul (⟨⟨toQuot, rfl⟩, fun _ _ ↦ rfl⟩ : sClosureClassCoker F S →+ _) k x

/-- Discrete topology on `sClosureClassCoker F S`. -/
scoped instance instTopologicalSpace : TopologicalSpace (sClosureClassCoker F S) := ⊥

scoped instance instDiscreteTopology : DiscreteTopology (sClosureClassCoker F S) := ⟨rfl⟩

scoped instance instIsTopologicalAddGroup : IsTopologicalAddGroup (sClosureClassCoker F S) := ⟨⟩

/-- Quotient action homomorphism on $D_{\notin S}(F_S) / Q_S(F)$. -/
@[expose]
def smulCoker (g : unramifiedOutsideGaloisGroup F S) :
    outsideDivisorModule F S ⧸ (sClosureToDivisorHom F S).toAddMonoidHom.range →+
      outsideDivisorModule F S ⧸ (sClosureToDivisorHom F S).toAddMonoidHom.range :=
  QuotientAddGroup.map _ _
    { toFun := fun d ↦ g • d
      map_zero' := smul_zero g
      map_add' := smul_add g }
    (fun d hd ↦ stable_range_sClosureToDivisorHom F S g d hd)

/-- Quotient Galois action on `sClosureClassCoker F S`. -/
scoped instance instSMul : SMul (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S) where
  smul g x := ⟨smulCoker g x.toQuot⟩

@[scoped simp]
theorem toQuot_smul (g : unramifiedOutsideGaloisGroup F S) (x : sClosureClassCoker F S) :
    (g • x).toQuot = smulCoker g x.toQuot := rfl

/-- Distributive multiplicative action of $G_{F, S}$ on `sClosureClassCoker F S`. -/
scoped instance instDistribMulAction :
    DistribMulAction (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S) where
  one_smul x := sClosureClassCoker.ext <| by
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective x.toQuot
    have hmk : ∀ γ : unramifiedOutsideGaloisGroup F S, ∀ y : outsideDivisorModule F S,
        smulCoker γ (QuotientAddGroup.mk y) = QuotientAddGroup.mk (γ • y) := fun _ _ ↦ rfl
    rw [toQuot_smul, ← hd, hmk, one_smul]
  mul_smul g h x := sClosureClassCoker.ext <| by
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective x.toQuot
    have hmk : ∀ γ : unramifiedOutsideGaloisGroup F S, ∀ y : outsideDivisorModule F S,
        smulCoker γ (QuotientAddGroup.mk y) = QuotientAddGroup.mk (γ • y) := fun _ _ ↦ rfl
    rw [toQuot_smul, toQuot_smul, toQuot_smul, ← hd, hmk, hmk, hmk, mul_smul]
  smul_zero g := sClosureClassCoker.ext (map_zero (smulCoker g))
  smul_add g x y := sClosureClassCoker.ext (map_add (smulCoker g) x.toQuot y.toQuot)

@[scoped simp]
theorem smulCoker_mk (g : unramifiedOutsideGaloisGroup F S) (d : outsideDivisorModule F S) :
    smulCoker g (QuotientAddGroup.mk d) = QuotientAddGroup.mk (g • d) := rfl

theorem toQuot_smul_mk (g : unramifiedOutsideGaloisGroup F S) (d : outsideDivisorModule F S) :
    (g • (⟨QuotientAddGroup.mk d⟩ : sClosureClassCoker F S)).toQuot =
      QuotientAddGroup.mk (g • d) := rfl

scoped instance instContinuousSMul :
    ContinuousSMul (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective x.toQuot
    refine Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (unramifiedOutsideGaloisGroup F S) d) (fun g hg ↦ ?_)
      (stabilizer_isOpen (unramifiedOutsideGaloisGroup F S) d)
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    have hx_eq : x = ⟨QuotientAddGroup.mk d⟩ := sClosureClassCoker.ext hd.symm
    rw [hx_eq]
    ext1
    rw [toQuot_smul_mk, hg]

end sClosureClassCoker

attribute [scoped instance] sClosureClassCoker.instAddCommGroup
  sClosureClassCoker.instTopologicalSpace sClosureClassCoker.instDiscreteTopology
  sClosureClassCoker.instIsTopologicalAddGroup sClosureClassCoker.instSMul
  sClosureClassCoker.instDistribMulAction sClosureClassCoker.instContinuousSMul
attribute [scoped simp] sClosureClassCoker.toQuot_zero sClosureClassCoker.toQuot_add
  sClosureClassCoker.toQuot_neg sClosureClassCoker.toQuot_nsmul
  sClosureClassCoker.toQuot_smul sClosureClassCoker.smulCoker_mk

/-- Short exact sequence $0 \to Q_S(F) \to D_{\notin S}(F_S) \to Q_{\mathrm{cl}, S}(F) \to 0$
of discrete $G_{F, S}$-modules. -/
@[expose]
def sClosureClassCokerShortExact (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    DiscreteShortExact (unramifiedOutsideGaloisGroup F S)
      (sClosureQuotient F S) (outsideDivisorModule F S) (sClosureClassCoker F S) where
  incl := (sClosureToDivisorHom F S).toAddMonoidHom
  proj :=
    { toFun := fun d ↦ ⟨QuotientAddGroup.mk d⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  incl_equivariant g q := (sClosureToDivisorHom F S).map_smul g q
  proj_equivariant _ _ := rfl
  incl_injective := sClosureToDivisorHom_injective F S
  proj_surjective c := by
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective c.toQuot
    exact ⟨d, sClosureClassCoker.ext hd⟩
  exact d := by
    change (⟨QuotientAddGroup.mk d⟩ : sClosureClassCoker F S) = 0 ↔
      d ∈ (sClosureToDivisorHom F S).toAddMonoidHom.range
    rw [sClosureClassCoker.ext_iff, sClosureClassCoker.toQuot_zero, QuotientAddGroup.eq_zero_iff]

/-- Every open subgroup of $G_{F, S}$ contains the fixing subgroup of a finite Galois
subextension $M / F$ inside $F_S$ that is unramified outside $S$. -/
theorem exists_galois_unramifiedOutside_fixing_le {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {H : Subgroup (unramifiedOutsideGaloisGroup F S)}
    (hH : IsOpen (H : Set (unramifiedOutsideGaloisGroup F S))) :
    ∃ M : IntermediateField F (AlgebraicClosure F),
      (FiniteDimensional F M ∧ IsGalois F M ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal) ∧
      M ≤ unramifiedOutsideMaximalField F S ∧
      (M.comap (unramifiedOutsideMaximalField F S).val).fixingSubgroup ≤ H := by
  have hnhds : (H : Set (unramifiedOutsideGaloisGroup F S)) ∈ 𝓝 1 := hH.mem_nhds H.one_mem
  obtain ⟨E, hfinE, hEH⟩ :=
    (krullTopology_mem_nhds_one_iff F (↥(unramifiedOutsideMaximalField F S)) _).mp hnhds
  have h_inst1 : FiniteDimensional F E := hfinE
  let b := Module.finBasis F E
  have hex_fin : ∀ m : ℕ, (hm : m ≤ Module.finrank F E) →
      ∃ M : IntermediateField F (AlgebraicClosure F),
        (FiniteDimensional F M ∧ IsGalois F M ∧
          ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal) ∧
        ∀ i : Fin (Module.finrank F E), i.1 < m → ((b i : E).1 : AlgebraicClosure F) ∈ M := by
    intro m hm
    induction m with
    | zero =>
      obtain ⟨M₀, hM₀, -, -⟩ := exists_galois_unramifiedOutside_pair
        (unramifiedOutsideMaximalField F S).one_mem (unramifiedOutsideMaximalField F S).one_mem
      exact ⟨M₀, hM₀, fun i hi ↦ absurd hi (Nat.not_lt_zero i.1)⟩
    | succ m ih =>
      obtain ⟨M₁, hM₁, hall₁⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin (Module.finrank F E) := ⟨m, hm⟩
      obtain ⟨M₂, hM₂, hx₂, -⟩ := exists_galois_unramifiedOutside_pair
        ((b idx : E).1.2) (unramifiedOutsideMaximalField F S).one_mem
      have h_inst2 : FiniteDimensional F M₁ := hM₁.1
      have h_inst3 : IsGalois F M₁ := hM₁.2.1
      have h_inst4 : FiniteDimensional F M₂ := hM₂.1
      have h_inst5 : IsGalois F M₂ := hM₂.2.1
      let M₃ := M₁ ⊔ M₂
      have hur₃ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
          Algebra.IsUnramifiedIn (𝓞 M₃) v.asIdeal :=
        fun v hv ↦ isUnramifiedIn_sup_of_subfields M₁ M₂ (hM₁.2.2 v hv) (hM₂.2.2 v hv)
      refine ⟨M₃, ⟨inferInstance, inferInstance, hur₃⟩, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (le_sup_left : M₁ ≤ M₃) (hall₁ i hlt)
      · have hidx : i = idx := Fin.ext heq
        rw [hidx]
        exact (le_sup_right : M₂ ≤ M₃) hx₂
  obtain ⟨M, hM, hall⟩ := hex_fin (Module.finrank F E) le_rfl
  have hM_le : M ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def]
    exact le_sSup hM
  refine ⟨M, hM, hM_le, ?_⟩
  have hE_le : E ≤ M.comap (unramifiedOutsideMaximalField F S).val := by
    intro x hx
    let xE : E := ⟨x, hx⟩
    have hxE : xE = ∑ i, (b.repr xE i) • b i := (b.sum_repr xE).symm
    have hval : (x : AlgebraicClosure F) =
        ∑ i, algebraMap F (AlgebraicClosure F) (b.repr xE i) * ((b i : E).1 : _) := by
      have h := congrArg (fun y : E ↦ ((y : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F)) hxE
      simpa [Algebra.smul_def] using h
    change (x : AlgebraicClosure F) ∈ M
    rw [hval]
    exact M.sum_mem fun i _ ↦ M.mul_mem (M.algebraMap_mem _) (hall i i.2)
  exact fun g hg ↦ hEH (IntermediateField.fixingSubgroup_antitone hE_le hg)

/-- Double-coset constancy: if $d \in D_{\notin S}(F_S)$ is fixed by
$V = \mathrm{Gal}(F_S / M)$, then $d_v(g)$ depends only on the contracted prime
$(g|_M)^{-1} \bullet w_{M, v}$ of $\mathcal{O}_M$. -/
private theorem outsideDivisor_apply_eq_of_contracted_smul_eq {F : Type u} [Field F]
    [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    {M : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F M]
    (hM_le : M ≤ unramifiedOutsideMaximalField F S)
    {d : outsideDivisorModule F S}
    (hd_fix : ∀ τ ∈ (M.comap (unramifiedOutsideMaximalField F S).val).fixingSubgroup,
      τ • d = d)
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})
    (g₁ g₂ : unramifiedOutsideGaloisGroup F S)
    (hprime : Ideal.comap (intRingHomOfSubfield hM_le) (g₁⁻¹ • chosenPrimeOver F S v.1) =
      Ideal.comap (intRingHomOfSubfield hM_le) (g₂⁻¹ • chosenPrimeOver F S v.1)) :
    d.toDFinsupp v g₁ = d.toDFinsupp v g₂ := by
  have h_inst6 : NumberField M := NumberField.of_module_finite F M
  let V := (M.comap (unramifiedOutsideMaximalField F S).val).fixingSubgroup
  have hV_closed : IsClosed (V : Set (unramifiedOutsideGaloisGroup F S)) :=
    (M.comap (unramifiedOutsideMaximalField F S).val).fixingSubgroup_isClosed
  have h_inst7 : CompactSpace V := isCompact_iff_compactSpace.mp hV_closed.isCompact
  let htopO : TopologicalSpace (𝓞 (↥(unramifiedOutsideMaximalField F S))) := ⊥
  have hdiscO : DiscreteTopology (𝓞 (↥(unramifiedOutsideMaximalField F S))) := ⟨rfl⟩
  have hcontG : ContinuousSMul (unramifiedOutsideGaloisGroup F S) (𝓞
      (↥(unramifiedOutsideMaximalField F S))) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun z ↦ by
      have hz : IsIntegral F (z : ↥(unramifiedOutsideMaximalField F S)) :=
        Algebra.IsIntegral.isIntegral (R := F) (z : ↥(unramifiedOutsideMaximalField F S))
      convert hz.isLocallyConstant_apply.isOpen_fiber (z :
          ↥(unramifiedOutsideMaximalField F S)) using 1
      ext g
      simp [MulAction.mem_stabilizer_iff, RingOfIntegers.ext_iff]
  let algOM : Algebra (𝓞 M) (𝓞 (↥(unramifiedOutsideMaximalField F S))) :=
      (intRingHomOfSubfield hM_le).toAlgebra
  have hsmulCommV : SMulCommClass V (𝓞 M) (𝓞 (↥(unramifiedOutsideMaximalField F S))) :=
    ⟨fun τ r z ↦ RingOfIntegers.ext <| Subtype.ext <| by
      have hmul : ((intRingHomOfSubfield hM_le r * z : 𝓞 (↥(unramifiedOutsideMaximalField F S))) :
          ↥(unramifiedOutsideMaximalField F S)) =
          (⟨((r : M) : AlgebraicClosure F), hM_le (r : M).2⟩ :
              ↥(unramifiedOutsideMaximalField F S)) *
            (z : ↥(unramifiedOutsideMaximalField F S)) := rfl
      change (τ.1 ((intRingHomOfSubfield hM_le r * z : 𝓞 (↥(unramifiedOutsideMaximalField F S))) :
        ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) =
        ((r : M) : AlgebraicClosure F) * (τ.1 (z : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F)
      rw [hmul, map_mul]
      have hfix : τ.1 ⟨((r : M) : AlgebraicClosure F), hM_le (r : M).2⟩ =
          ⟨((r : M) : AlgebraicClosure F), hM_le (r : M).2⟩ :=
        τ.2 ⟨⟨((r : M) : AlgebraicClosure F), hM_le (r : M).2⟩, (r : M).2⟩
      rw [hfix]
      rfl⟩
  have hcontV : ContinuousSMul V (𝓞 (↥(unramifiedOutsideMaximalField F S))) :=
    ⟨(continuous_smul (M := unramifiedOutsideGaloisGroup F S)
      (X := 𝓞 (↥(unramifiedOutsideMaximalField F S)))).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hinvV : Algebra.IsInvariant (𝓞 M) (𝓞 (↥(unramifiedOutsideMaximalField F S))) V :=
    ⟨fun z hz ↦ by
      have hz_fix : (z : ↥(unramifiedOutsideMaximalField F S)) ∈ IntermediateField.fixedField V :=
        (IntermediateField.mem_fixedField_iff V (z : ↥(unramifiedOutsideMaximalField F S))).mpr
          fun τ hτ ↦ congrArg Subtype.val (hz ⟨τ, hτ⟩)
      have hff : IntermediateField.fixedField V =
          M.comap (unramifiedOutsideMaximalField F S).val :=
        InfiniteGalois.fixedField_fixingSubgroup _
      rw [hff] at hz_fix
      have hzM : ((z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) ∈ M := hz_fix
      have hintZ : IsIntegral ℤ (⟨((z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F),
          hzM⟩ : M) := by
        have h1 : IsIntegral ℤ ((z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) :=
          z.2.map (unramifiedOutsideMaximalField F S).val.toRingHom.toIntAlgHom
        exact (isIntegral_algHom_iff M.val.toRingHom.toIntAlgHom M.val.injective).mp h1
      exact ⟨⟨⟨((z : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F), hzM⟩, hintZ⟩,
        RingOfIntegers.ext (Subtype.ext rfl)⟩⟩
  let P₁ : Ideal (𝓞 (↥(unramifiedOutsideMaximalField F S))) := g₁⁻¹ • chosenPrimeOver F S v.1
  let P₂ : Ideal (𝓞 (↥(unramifiedOutsideMaximalField F S))) := g₂⁻¹ • chosenPrimeOver F S v.1
  have hP₁p : P₁.IsPrime := (inferInstance : (chosenPrimeOver F S v.1).IsPrime).smul g₁⁻¹
  have hP₂p : P₂.IsPrime := (inferInstance : (chosenPrimeOver F S v.1).IsPrime).smul g₂⁻¹
  obtain ⟨τ, hτ⟩ :=
    Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 M) (G := V) P₁ P₂ hprime
  have hδ_mem : g₁ * τ.1⁻¹ * g₂⁻¹ ∈ outsideDecompSubgroup F S v.1 := by
    rw [mem_outsideDecompSubgroup_iff]
    have h1 : P₂ = (τ.1 * g₁⁻¹) • chosenPrimeOver F S v.1 := by
      rw [mul_smul]
      exact hτ
    have h2 := congrArg (fun I : Ideal (𝓞 (↥(unramifiedOutsideMaximalField F S))) ↦ (g₁ *
        τ.1⁻¹) • I) h1
    rw [smul_smul, smul_smul, show (g₁ * τ.1⁻¹) * (τ.1 * g₁⁻¹) = 1 by group, one_smul] at h2
    simpa [P₂, mul_assoc] using h2
  let δ : outsideDecompSubgroup F S v.1 := ⟨g₁ * τ.1⁻¹ * g₂⁻¹, hδ_mem⟩
  have hg₁_eq : g₁ = δ.1 * (g₂ * τ.1) := by
    change g₁ = (g₁ * τ.1⁻¹ * g₂⁻¹) * (g₂ * τ.1)
    group
  have hτ_fix : d.toDFinsupp v (g₂ * τ.1) = d.toDFinsupp v g₂ := by
    have h := congrArg (fun d' : outsideDivisorModule F S ↦ d'.toDFinsupp v g₂)
      (hd_fix τ.1 τ.2)
    rwa [outsideDivisorModule.toDFinsupp_smul_apply, DiscreteCoind.coe_smul] at h
  rw [hg₁_eq, DiscreteCoind.apply_mul, TrivialInt.smul_eq_self, hτ_fix]

/-- Every element of `sClosureClassCoker F S` is torsion (annihilated by a positive class
number). -/
theorem exists_pos_nsmul_sClosureClassCoker_eq_zero {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (c : sClosureClassCoker F S) :
    ∃ m : ℕ, 0 < m ∧ m • c = 0 := by
  classical
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective c.toQuot
  have hc_eq : c = ⟨QuotientAddGroup.mk d⟩ := sClosureClassCoker.ext hd.symm
  obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, hM_le, hfix_le⟩ :=
    exists_galois_unramifiedOutside_fixing_le
      (stabilizer_isOpen (unramifiedOutsideGaloisGroup F S) d)
  have h_inst8 : FiniteDimensional F M := hfinM
  have h_inst9 : IsGalois F M := hgalM
  have h_inst10 : NumberField M := NumberField.of_module_finite F M
  let hM : ℕ := NumberField.classNumber M
  refine ⟨hM, NumberField.classNumber_pos M, ?_⟩
  have hprinc : ∀ w : HeightOneSpectrum (𝓞 M),
      ∃ γ : Mˣ, w.valuation M (γ : M) = WithZero.exp (-(hM : ℤ)) ∧
        ∀ w' : HeightOneSpectrum (𝓞 M), w' ≠ w → w'.valuation M (γ : M) = 1 := by
    intro w
    let Iw : (Ideal (𝓞 M))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr w.ne_bot⟩
    have hpow1 : ClassGroup.mk0 (Iw ^ hM) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one
    have hpr : Submodule.IsPrincipal ((Iw ^ hM : (Ideal (𝓞 M))⁰) : Ideal (𝓞 M)) :=
      (ClassGroup.mk0_eq_one_iff (Iw ^ hM).2).mp hpow1
    obtain ⟨γ₀, hγ₀⟩ := hpr.principal
    have hspan : Ideal.span {γ₀} = w.asIdeal ^ hM := hγ₀.symm
    have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Ideal.span_singleton_zero] at hspan
      exact pow_ne_zero hM w.ne_bot hspan.symm
    let γ : Mˣ := Units.mk0 (algebraMap (𝓞 M) M γ₀)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).mpr hγ₀_ne)
    refine ⟨γ, ?_, ?_⟩
    · have hcnt : ∀ k : ℕ,
          (Associates.mk w.asIdeal).count (Associates.mk (w.asIdeal ^ k)).factors = k := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero, Associates.mk_one, Associates.factors_one,
            Associates.count_zero w.associates_irreducible]
        | succ k ih =>
          have hne1 : Associates.mk (w.asIdeal ^ k) ≠ 0 := by
            rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
            exact pow_ne_zero k w.ne_bot
          have hne2 : Associates.mk w.asIdeal ≠ 0 := by
            rw [Associates.mk_ne_zero, Ideal.zero_eq_bot]
            exact w.ne_bot
          rw [pow_succ, ← Associates.mk_mul_mk,
            Associates.count_mul hne1 hne2 w.associates_irreducible,
            ih, Associates.count_self w.associates_irreducible]
      change w.valuation M (algebraMap (𝓞 M) M γ₀) = _
      rw [w.valuation_of_algebraMap, w.intValuation_if_neg hγ₀_ne, hspan, hcnt hM]
    · intro w' hw'
      change w'.valuation M (algebraMap (𝓞 M) M γ₀) = 1
      rw [w'.valuation_of_algebraMap, w'.intValuation_eq_one_iff]
      intro hmem
      have hle : w.asIdeal ^ hM ≤ w'.asIdeal := by
        rw [← hspan, Ideal.span_singleton_le_iff_mem]
        exact hmem
      have hw_le : w.asIdeal ≤ w'.asIdeal := fun y hy ↦
        w'.isPrime.mem_of_pow_mem hM (hle (Ideal.pow_mem_pow hy hM))
      exact hw' (HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top hw_le).symm)
  choose γf hγ_self hγ_other using hprinc
  have hfin_primesAt : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      {w : HeightOneSpectrum (𝓞 M) | w.under (𝓞 F) = v.1}.Finite := fun v ↦
    (Ideal.finite_factors (I := Ideal.map (algebraMap (𝓞 F) (𝓞 M)) v.1.asIdeal) (by
      intro hbot
      exact v.1.ne_bot ((Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M))).mp hbot))).subset
      fun w hw ↦ Ideal.dvd_iff_le.mpr (by
        rw [Ideal.map_le_iff_le_comap]
        exact (congrArg HeightOneSpectrum.asIdeal hw).symm.le)
  let primesAt (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) : Finset (HeightOneSpectrum (𝓞 M)) :=
    (hfin_primesAt v).toFinset
  have hmem_primesAt : ∀ (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})
      (w : HeightOneSpectrum (𝓞 M)), w ∈ primesAt v ↔ w.under (𝓞 F) = v.1 :=
    fun v _ ↦ (hfin_primesAt v).mem_toFinset
  let coeffAt (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})
      (w : HeightOneSpectrum (𝓞 M)) : ℤ :=
    if hw : w.under (𝓞 F) = v.1 then
      have h_inst11 : w.asIdeal.LiesOver v.1.asIdeal :=
        ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
      have h_inst12 : (contractedPlace v.1 hM_le).asIdeal.LiesOver v.1.asIdeal :=
        ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
      let γw := Classical.choose (Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal w.asIdeal
        (contractedPlace v.1 hM_le).asIdeal (M ≃ₐ[F] M))
      let σw := Classical.choose (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γw)
      (d.toDFinsupp v (AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField F S) σw)).val
    else 0
  let bM : Mˣ := ∏ v ∈ d.toDFinsupp.support, ∏ w ∈ primesAt v, (γf w) ^ (coeffAt v w)
  let jM : M →ₐ[F] ↥(unramifiedOutsideMaximalField F S) := IntermediateField.inclusion hM_le
  let bu : (↥(unramifiedOutsideMaximalField F S))ˣ := Units.map jM.toMonoidHom bM
  suffices hdiv : sClosureToDivisorHom F S ⟨QuotientGroup.mk bu⟩ = hM • d by
    rw [hc_eq]
    ext1
    rw [sClosureClassCoker.toQuot_nsmul, sClosureClassCoker.toQuot_zero,
      ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨⟨QuotientGroup.mk bu⟩, hdiv⟩
  ext1
  refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
  rw [sClosureToDivisorHom_mk, sClosureUnitsToDivisorRaw_apply,
    outsideDivisorModule.toDFinsupp_nsmul, DFinsupp.nsmul_apply, IsSMulApply.smul_apply,
    TrivialInt.val_nsmul]
  set σ := Classical.choose (surjective_unramifiedOutsideMk F S g)
  have hσ : unramifiedOutsideMk F S σ = g :=
    Classical.choose_spec (surjective_unramifiedOutsideMk F S g)
  let gM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M (galAut σ)
  have hbu_smul : (((gM • bM : Mˣ) : M) : AlgebraicClosure F) =
      (((g • bu : (↥(unramifiedOutsideMaximalField F S))ˣ) : ↥(unramifiedOutsideMaximalField F S)) :
          AlgebraicClosure F) := by
    have h1 : (((gM • bM : Mˣ) : M) : AlgebraicClosure F) =
        (galAut σ) ((bM : M) : AlgebraicClosure F) :=
      (galAut σ).restrictNormal_commutes M (bM : M)
    have h2 : (((g • bu : (↥(unramifiedOutsideMaximalField F S))ˣ) :
        ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F) = (galAut σ) ((bu : ↥(unramifiedOutsideMaximalField F S)) : _) := by
      rw [← hσ, unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
    exact h1.trans h2.symm
  rw [SClosureFieldUnitsAdd.toMul_smul,
    outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le (gM • bM) (g • bu) hbu_smul]
  let w₀ := contractedPlace v.1 hM_le
  have hw₀_lies : w₀.asIdeal.LiesOver v.1.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
  have h_inst13 : w₀.asIdeal.LiesOver v.1.asIdeal := hw₀_lies
  have hwp : (gM⁻¹ • w₀.asIdeal).IsPrime := w₀.isPrime.smul gM⁻¹
  have hwl : (gM⁻¹ • w₀.asIdeal).LiesOver v.1.asIdeal := hw₀_lies.smul gM⁻¹
  let wg : HeightOneSpectrum (𝓞 M) :=
    ⟨gM⁻¹ • w₀.asIdeal, hwp, fun hbot ↦ v.1.ne_bot (by
      rw [hwl.over, Ideal.under_def, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M)))⟩
  have hwg_under : wg.under (𝓞 F) = v.1 := HeightOneSpectrum.ext hwl.over.symm
  have hval_eq : w₀.valuation M ((gM • bM : Mˣ) : M) = wg.valuation M (bM : M) :=
    valuation_apply_eq_of_asIdeal_eq_smul (w := wg) (w' := w₀) gM
      (smul_inv_smul gM w₀.asIdeal).symm (bM : M)
  have hval_bM : wg.valuation M (bM : M) =
      WithZero.exp (-(hM : ℤ) * (if v ∈ d.toDFinsupp.support then coeffAt v wg else 0)) := by
    have hcoe_prod : (bM : M) =
        ∏ v' ∈ d.toDFinsupp.support,
          ∏ w' ∈ primesAt v', (((γf w') ^ (coeffAt v' w') : Mˣ) : M) := by
      change Units.coeHom M bM = _
      simp only [bM, map_prod]
      rfl
    rw [hcoe_prod, map_prod]
    have hinner : ∀ v' ∈ d.toDFinsupp.support,
        wg.valuation M (∏ w' ∈ primesAt v', (((γf w') ^ (coeffAt v' w') : Mˣ) : M)) =
          if v' = v then WithZero.exp (-(hM : ℤ) * coeffAt v wg) else 1 := by
      intro v' _
      rw [map_prod]
      by_cases hvv : v' = v
      · subst hvv
        rw [ite_eq_left rfl, Finset.prod_eq_single wg]
        · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hγ_self wg, ← WithZero.exp_zsmul,
            zsmul_eq_mul, Int.cast_id, mul_comm]
        · intro w' _ hw'ne
          rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hγ_other w' wg hw'ne.symm, one_zpow]
        · intro hnot
          exact absurd ((hmem_primesAt v' wg).mpr hwg_under) hnot
      · rw [ite_eq_right hvv]
        refine Finset.prod_eq_one fun w' hw' ↦ ?_
        have hw'_ne : wg ≠ w' := fun heq ↦ hvv <| Subtype.ext <|
          (((hmem_primesAt v' w').mp hw').symm.trans (heq ▸ hwg_under))
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hγ_other w' wg hw'_ne, one_zpow]
    rw [Finset.prod_congr rfl hinner]
    by_cases hvs : v ∈ d.toDFinsupp.support
    · rw [ite_eq_left hvs, Finset.prod_ite_eq', ite_eq_left hvs]
    · rw [ite_eq_right hvs, mul_zero, WithZero.exp_zero, Finset.prod_ite_eq', ite_eq_right hvs]
  have hcoeff_eq :
      (if v ∈ d.toDFinsupp.support then coeffAt v wg else 0) = (d.toDFinsupp v g).val := by
    by_cases hvs : v ∈ d.toDFinsupp.support
    · rw [ite_eq_left hvs]
      simp only [coeffAt, dite_eq_left hwg_under]
      have h_inst14 : wg.asIdeal.LiesOver v.1.asIdeal :=
        ⟨(congrArg HeightOneSpectrum.asIdeal hwg_under).symm⟩
      set γw := Classical.choose (Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal wg.asIdeal
        w₀.asIdeal (M ≃ₐ[F] M))
      have hγw : γw • wg.asIdeal = w₀.asIdeal :=
        Classical.choose_spec (Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal wg.asIdeal
          w₀.asIdeal (M ≃ₐ[F] M))
      set σw := Classical.choose (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γw)
      have hσw : AlgEquiv.restrictNormalHom M σw = γw :=
        Classical.choose_spec (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γw)
      let gw : unramifiedOutsideGaloisGroup F S :=
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField F S) σw
      refine congrArg TrivialInt.val <| outsideDivisor_apply_eq_of_contracted_smul_eq hM_le
        (fun τ hτ ↦ hfix_le hτ) v gw g ?_
      have h1 := contractedPlace_smul_asIdeal v.1 hM_le gw
      have h2 := contractedPlace_smul_asIdeal v.1 hM_le g
      set σw' := Classical.choose (surjective_unramifiedOutsideMk F S gw)
      have hσw' : unramifiedOutsideMk F S σw' = gw :=
        Classical.choose_spec (surjective_unramifiedOutsideMk F S gw)
      have hres_eq : AlgEquiv.restrictNormalHom M (galAut σw') = γw := by
        rw [← hσw]
        ext x
        have hc1 := (galAut σw').restrictNormal_commutes M x
        have hc2 := σw.restrictNormal_commutes M x
        have hc3 : (galAut σw') (x : AlgebraicClosure F) = σw (x : AlgebraicClosure F) := by
          have hmk := congrArg (fun φ : unramifiedOutsideGaloisGroup F S ↦
            (φ ⟨(x : AlgebraicClosure F), hM_le x.2⟩ : AlgebraicClosure F)) hσw'
          rw [unramifiedOutsideMk_apply] at hmk
          have hm1 := (galAut σw').restrictNormal_commutes
            (unramifiedOutsideMaximalField F S) ⟨(x : AlgebraicClosure F), hM_le x.2⟩
          have hm2 := σw.restrictNormal_commutes
            (unramifiedOutsideMaximalField F S) ⟨(x : AlgebraicClosure F), hM_le x.2⟩
          exact hm1.symm.trans (hmk.trans hm2)
        exact hc1.trans (hc3.trans hc2.symm)
      change (AlgEquiv.restrictNormalHom M (galAut σw'))⁻¹ • w₀.asIdeal = _ at h1
      change gM⁻¹ • w₀.asIdeal = _ at h2
      rw [hres_eq] at h1
      have hγw_inv : γw⁻¹ • w₀.asIdeal = wg.asIdeal := by rw [← hγw, inv_smul_smul]
      exact h1.symm.trans (hγw_inv.trans h2)
    · rw [ite_eq_right hvs]
      have hd0 : d.toDFinsupp v = 0 := not_not.mp (mt DFinsupp.mem_support_iff.mpr hvs)
      rw [hd0]
      rfl
  rw [hcoeff_eq] at hval_bM
  have hw₀_val : w₀.valuationOfNeZero (gM • bM) =
      Multiplicative.ofAdd (-(hM : ℤ) * (d.toDFinsupp v g).val) :=
    WithZero.coe_injective ((w₀.valuationOfNeZero_eq (gM • bM)).trans (hval_eq.trans hval_bM))
  rw [hw₀_val, toAdd_ofAdd, nsmul_eq_mul]
  ring

/-- Multiplication by $\ell$ on $Q_{\mathrm{cl}, S}(F)$ is injective when
`primesAboveSet F ℓ ⊆ S`. -/
theorem ell_nsmul_sClosureClassCoker_injective {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) :
    Function.Injective (fun c : sClosureClassCoker F S ↦ ℓ • c) := by
  have hinj_hom : Function.Injective
      (nsmulAddMonoidHom ℓ : sClosureClassCoker F S →+ sClosureClassCoker F S) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective c.toQuot
    have hc_eq : c = ⟨QuotientAddGroup.mk d⟩ := sClosureClassCoker.ext hd.symm
    rw [hc_eq] at hc ⊢
    change ℓ • (⟨QuotientAddGroup.mk d⟩ : sClosureClassCoker F S) = 0 at hc
    have hmem : ℓ • d ∈ (sClosureToDivisorHom F S).toAddMonoidHom.range := by
      have h1 := congrArg sClosureClassCoker.toQuot hc
      rw [sClosureClassCoker.toQuot_nsmul, sClosureClassCoker.toQuot_zero,
        ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h1
      exact h1
    obtain ⟨q, hq⟩ := hmem
    change sClosureToDivisorHom F S q = ℓ • d at hq
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toQuot
    have hq_eq : q = ⟨QuotientGroup.mk u⟩ := sClosureQuotient.ext hu.symm
    rw [hq_eq, sClosureToDivisorHom_mk] at hq
    obtain ⟨M₁, hM₁, _, _⟩ :=
      exists_galois_unramifiedOutside_fixing_le
        (stabilizer_isOpen (unramifiedOutsideGaloisGroup F S) d)
    obtain ⟨M₂, hM₂, hu₂, -⟩ :=
      exists_galois_unramifiedOutside_pair u.1.2 (unramifiedOutsideMaximalField F S).one_mem
    have h_inst15 : FiniteDimensional F M₁ := hM₁.1
    have h_inst16 : IsGalois F M₁ := hM₁.2.1
    have h_inst17 : FiniteDimensional F M₂ := hM₂.1
    have h_inst18 : IsGalois F M₂ := hM₂.2.1
    let M := M₁ ⊔ M₂
    have h_inst19 : NumberField M := NumberField.of_module_finite F M
    have hurM : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal :=
      fun v hv ↦ isUnramifiedIn_sup_of_subfields M₁ M₂ (hM₁.2.2 v hv) (hM₂.2.2 v hv)
    have hM_le : M ≤ unramifiedOutsideMaximalField F S := by
      rw [unramifiedOutsideMaximalField_def]
      exact le_sSup ⟨inferInstance, inferInstance, hurM⟩
    let b : Mˣ := Units.mk0 ⟨(u.1 : AlgebraicClosure F), (le_sup_right : M₂ ≤ M) hu₂⟩
      (fun h0 ↦ u.ne_zero (Subtype.ext (congrArg (Subtype.val : M → AlgebraicClosure F) h0)))
    have hb_dvd : ∀ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 F) ∉ S →
        ((ℓ ^ 1 : ℕ) : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero b) := by
      intro w hw
      let v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} := ⟨w.under (𝓞 F), hw⟩
      let w₀ := contractedPlace v.1 hM_le
      have h_inst20 : w.asIdeal.LiesOver v.1.asIdeal := ⟨rfl⟩
      have h_inst21 : w₀.asIdeal.LiesOver v.1.asIdeal :=
        ⟨(congrArg HeightOneSpectrum.asIdeal (contractedPlace_under v.1 hM_le)).symm⟩
      obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal w.asIdeal w₀.asIdeal
        (M ≃ₐ[F] M)
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γ
      let g : unramifiedOutsideGaloisGroup F S :=
        AlgEquiv.restrictNormalHom (unramifiedOutsideMaximalField F S) σ
      have heval : outsideOrdAt v.1 v.2 ((g • (⟨u⟩ : SClosureFieldUnitsAdd F S)).toMul) =
          ℓ • (d.toDFinsupp v g).val := by
        have h := congrArg (fun d' : outsideDivisorModule F S ↦ (d'.toDFinsupp v g).val) hq
        rwa [sClosureUnitsToDivisorRaw_apply, outsideDivisorModule.toDFinsupp_nsmul,
          DFinsupp.nsmul_apply, IsSMulApply.smul_apply, TrivialInt.val_nsmul] at h
      have hb_smul : (((γ • b : Mˣ) : M) : AlgebraicClosure F) =
          (((g • u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
              ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := by
        have h1 : (((γ • b : Mˣ) : M) : AlgebraicClosure F) =
            σ ((b : M) : AlgebraicClosure F) := by
          rw [← hσ]
          exact σ.restrictNormal_commutes M (b : M)
        have h2 : (((g • u : (↥(unramifiedOutsideMaximalField F S))ˣ) :
            ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) = σ ((u : ↥(unramifiedOutsideMaximalField F S)) : _) :=
          σ.restrictNormal_commutes (unramifiedOutsideMaximalField F S) _
        exact h1.trans h2.symm
      rw [SClosureFieldUnitsAdd.toMul_smul,
        outsideOrdAt_eq_of_mem v.1 v.2 hurM hM_le (γ • b) (g • u) hb_smul] at heval
      have hw_val : w.valuationOfNeZero b = w₀.valuationOfNeZero (γ • b) := by
        apply WithZero.coe_injective
        rw [valuationOfNeZero_eq, valuationOfNeZero_eq]
        exact (valuation_apply_eq_of_asIdeal_eq_smul (w := w) (w' := w₀) γ hγ.symm (b : M)).symm
      rw [hw_val, pow_one]
      refine ⟨-(d.toDFinsupp v g).val, ?_⟩
      have hneg := congrArg Neg.neg heval
      simpa [nsmul_eq_mul, mul_neg] using hneg
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((b : M) : AlgebraicClosure F) hℓ.out.pos
    have hβ_mem : β ∈ unramifiedOutsideMaximalField F S :=
      mem_unramifiedOutside_of_dvd_valuation hSℓ 1 hurM b hb_dvd (by simpa [pow_one] using hβ)
    have hβ_ne : (⟨β, hβ_mem⟩ : ↥(unramifiedOutsideMaximalField F S)) ≠ 0 := fun h0 ↦ by
      have h0' : β = 0 := congrArg (Subtype.val : ↥(unramifiedOutsideMaximalField F S) →
          AlgebraicClosure F) h0
      rw [h0', zero_pow hℓ.out.ne_zero] at hβ
      exact b.ne_zero (Subtype.ext hβ.symm)
    let βu : (↥(unramifiedOutsideMaximalField F S))ˣ := Units.mk0 ⟨β, hβ_mem⟩ hβ_ne
    have hβu_pow : βu ^ ℓ = u := Units.ext (Subtype.ext hβ)
    have hd_eq : sClosureToDivisorHom F S ⟨QuotientGroup.mk βu⟩ = d := by
      ext1
      refine DFinsupp.ext fun v ↦ DiscreteCoind.ext fun g ↦ TrivialInt.ext ?_
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero : (ℓ : ℤ) ≠ 0)
      have heval := congrArg (fun d' : outsideDivisorModule F S ↦ (d'.toDFinsupp v g).val) hq
      have hpow_div : sClosureToDivisorHom F S ⟨QuotientGroup.mk u⟩ =
          ℓ • sClosureToDivisorHom F S ⟨QuotientGroup.mk βu⟩ := by
        have hmk : (⟨QuotientGroup.mk u⟩ : sClosureQuotient F S) =
            ℓ • ⟨QuotientGroup.mk βu⟩ := by
          ext1
          change (QuotientGroup.mk u : (↥(unramifiedOutsideMaximalField F S))ˣ ⧸ sClosureUnits F
              S) =
            (QuotientGroup.mk βu : (↥(unramifiedOutsideMaximalField F S))ˣ ⧸ sClosureUnits F S) ^ ℓ
          rw [← QuotientGroup.mk_pow, hβu_pow]
        rw [hmk, map_nsmul]
      have hlhs := congrArg (fun d' : outsideDivisorModule F S ↦ (d'.toDFinsupp v g).val)
        hpow_div
      simp only [sClosureToDivisorHom_mk, outsideDivisorModule.toDFinsupp_nsmul,
        DFinsupp.nsmul_apply, IsSMulApply.smul_apply, TrivialInt.val_nsmul,
        nsmul_eq_mul] at heval hlhs ⊢
      exact hlhs.symm.trans heval
    ext1
    rw [sClosureClassCoker.toQuot_zero, QuotientAddGroup.eq_zero_iff]
    exact ⟨⟨QuotientGroup.mk βu⟩, hd_eq⟩
  exact hinj_hom

/-- Every element of $Q_{\mathrm{cl}, S}(F)$ is annihilated by a positive integer coprime to
$\ell$ when `primesAboveSet F ℓ ⊆ S`. -/
theorem exists_coprime_nsmul_sClosureClassCoker_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (c : sClosureClassCoker F S) :
    ∃ q : ℕ, 0 < q ∧ Nat.Coprime ℓ q ∧ q • c = 0 := by
  have hinj := ell_nsmul_sClosureClassCoker_injective (F := F) hSℓ
  obtain ⟨m₀, hm₀_pos, hm₀⟩ := exists_pos_nsmul_sClosureClassCoker_eq_zero c
  have hrec : ∀ m : ℕ, 0 < m → m • c = 0 →
      ∃ q : ℕ, 0 < q ∧ Nat.Coprime ℓ q ∧ q • c = 0 := by
    intro m
    refine Nat.strongRecOn m fun n ih hn_pos hnc ↦ ?_
    by_cases hdvd : ℓ ∣ n
    · obtain ⟨n₁, hn₁⟩ := hdvd
      have hn₁_pos : 0 < n₁ := by
        by_contra hle
        have h0 : n₁ = 0 := Nat.eq_zero_of_not_pos hle
        rw [h0, mul_zero] at hn₁
        exact hn_pos.ne' hn₁
      have hn₁_lt : n₁ < n := by
        rw [hn₁]
        exact (Nat.lt_mul_iff_one_lt_left hn₁_pos).mpr hℓ.out.one_lt
      have hn₁_c : n₁ • c = 0 := by
        refine hinj ?_
        dsimp only
        rw [← mul_nsmul', ← hn₁, hnc, smul_zero]
      exact ih n₁ hn₁_lt hn₁_pos hn₁_c
    · exact ⟨n, hn_pos, hℓ.out.coprime_iff_not_dvd.mpr hdvd, hnc⟩
  exact hrec m₀ hm₀_pos hm₀

theorem eq_zero_of_coprime_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    {m q : ℕ} (hcop : Nat.Coprime m q) {x : A} (hm : m • x = 0) (hq : q • x = 0) :
    x = 0 := by
  let a : ℤ := Nat.gcdA m q
  let b : ℤ := Nat.gcdB m q
  have hbez : (m : ℤ) * a + (q : ℤ) * b = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab m q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    linarith
  have hmz : (m : ℤ) • x = 0 := by simpa using hm
  have hqz : (q : ℤ) • x = 0 := by simpa using hq
  calc x = ((m : ℤ) * a + (q : ℤ) * b) • x := by rw [hbez, one_zsmul]
    _ = a • ((m : ℤ) • x) + b • ((q : ℤ) • x) := by
        rw [add_zsmul, mul_comm (m : ℤ) a, mul_comm (q : ℤ) b, mul_zsmul, mul_zsmul]
    _ = 0 := by rw [hmz, hqz, zsmul_zero, zsmul_zero, add_zero]

/-- Multiplication by $\ell$ on $Q_{\mathrm{cl}, S}(F)$ is bijective when
`primesAboveSet F ℓ ⊆ S`. -/
theorem bijective_ell_nsmul_sClosureClassCoker {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) :
    Function.Bijective (fun c : sClosureClassCoker F S ↦ ℓ • c) := by
  refine ⟨ell_nsmul_sClosureClassCoker_injective (F := F) hSℓ, fun c ↦ ?_⟩
  obtain ⟨q, _, hcop, hqc⟩ := exists_coprime_nsmul_sClosureClassCoker_eq_zero hSℓ c
  let a : ℤ := Nat.gcdA ℓ q
  let b : ℤ := Nat.gcdB ℓ q
  have hbez : (ℓ : ℤ) * a + (q : ℤ) * b = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab ℓ q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h1
    linarith
  have hqz : (q : ℤ) • c = 0 := by simpa using hqc
  have hsum : (ℓ : ℤ) • (a • c) = c := by
    calc (ℓ : ℤ) • (a • c)
        = ((ℓ : ℤ) * a) • c + b • ((q : ℤ) • c) := by
          rw [hqz, zsmul_zero, add_zero, mul_zsmul]
      _ = ((ℓ : ℤ) * a + (q : ℤ) * b) • c := by
          rw [add_zsmul, mul_comm (q : ℤ) b, ← mul_zsmul]
      _ = c := by rw [hbez, one_zsmul]
  exact ⟨a • c, by simpa using hsum⟩

private def ellPowEquivClassCoker {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) :
    sClosureClassCoker F S ≃+ sClosureClassCoker F S :=
  AddEquiv.ofBijective (nsmulAddMonoidHom (ℓ ^ k)) (by
    induction k with
    | zero =>
      refine ⟨fun x y h ↦ by simpa using h, fun y ↦ ⟨y, by simp⟩⟩
    | succ k ih =>
      have h1 := bijective_ell_nsmul_sClosureClassCoker F S hSℓ
      have hcomp : (fun c : sClosureClassCoker F S ↦ (ℓ ^ (k + 1)) • c) =
          (fun c ↦ ℓ • c) ∘ (fun c ↦ (ℓ ^ k) • c) := by
        funext c
        rw [Function.comp_apply, ← mul_nsmul', pow_succ']
      change Function.Bijective (fun c : sClosureClassCoker F S ↦ (ℓ ^ (k + 1)) • c)
      rw [hcomp]
      exact h1.comp ih)

private def ellPowMulHomClassCoker {ℓ : ℕ}
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (k : ℕ) :
    sClosureClassCoker F S →+[unramifiedOutsideGaloisGroup F S] sClosureClassCoker F S where
  toFun c := (ℓ ^ k) • c
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _
  map_smul' g c := (smul_comm g (ℓ ^ k) c).symm

private theorem bijective_ellPowMulHomClassCoker {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) :
    Function.Bijective (ellPowMulHomClassCoker (ℓ := ℓ) F S k) := by
  change Function.Bijective (fun c : sClosureClassCoker F S ↦ (ℓ ^ k) • c)
  exact (ellPowEquivClassCoker F S hSℓ k).bijective

private theorem bijective_ellPow_nsmul_h1_classCoker {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (k : ℕ) :
    Function.Bijective (fun x : H1 (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S) ↦
      (ℓ ^ k) • x) := by
  let f := ellPowMulHomClassCoker (ℓ := ℓ) F S k
  have hf := explicitCoeff1_bijective
    (G := unramifiedOutsideGaloisGroup F S) (M := sClosureClassCoker F S)
    (f := f) (bijective_ellPowMulHomClassCoker F S hSℓ k)
  have heq :
      ⇑(explicitCoeff1 (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S)
        f continuous_of_discreteTopology) =
        fun x ↦ (ℓ ^ k) • x :=
    funext fun x ↦ explicitCoeff1_eq_nsmul _ _ f continuous_of_discreteTopology (fun _ ↦ rfl) x
  rwa [heq] at hf

private theorem ellPow_nsmul_h2_classCoker_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {k : ℕ}
    {x : H2 (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S)}
    (hx : (ℓ ^ k) • x = 0) : x = 0 := by
  let f := ellPowMulHomClassCoker (ℓ := ℓ) F S k
  have hf := explicitCoeff2_bijective
    (G := unramifiedOutsideGaloisGroup F S) (M := sClosureClassCoker F S)
    (f := f) (bijective_ellPowMulHomClassCoker F S hSℓ k)
  have heq := explicitCoeff2_eq_nsmul (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S)
    f continuous_of_discreteTopology (fun _ ↦ rfl) x
  exact hf.1
    (heq.trans (hx.trans (explicitCoeff2 _ _ f continuous_of_discreteTopology).map_zero.symm))

/-- Vanishing of $H^1_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$ via Shapiro's lemma and
compactness of decomposition stabilizers. -/
theorem subsingleton_h1_outsideDivisorModule (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Subsingleton (H1 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)) := by
  classical
  let G := unramifiedOutsideGaloisGroup F S
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hfin_range : (Set.range (c : G → outsideDivisorModule F S)).Finite :=
      ((IsLocallyConstant.iff_continuous _).mpr (mem_Z1_iff.mp c.2).1).range_finite
    let suppSet : Finset {v : HeightOneSpectrum (𝓞 F) // v ∉ S} :=
      hfin_range.toFinset.biUnion (fun d ↦ d.toDFinsupp.support)
    have hzero_off : ∀ (g : G) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}),
        v ∉ suppSet → ((c : G → outsideDivisorModule F S) g).toDFinsupp v = 0 := by
      intro g v hv
      by_contra hne
      exact hv (Finset.mem_biUnion.mpr
        ⟨(c : G → _) g, hfin_range.mem_toFinset.mpr ⟨g, rfl⟩,
          DFinsupp.mem_support_iff.mpr hne⟩)
    have htriv_coord : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        ∃ m : DiscreteCoind G (outsideDecompSubgroup F S v.1)
            (TrivialInt (outsideDecompSubgroup F S v.1)),
          ∀ g : G, g • m - m = ((c : G → outsideDivisorModule F S) g).toDFinsupp v := by
      intro v
      let D := outsideDecompSubgroup F S v.1
      have hD_closed := isClosed_outsideDecompSubgroup F S v.1
      have h_inst22 : CompactSpace D := isCompact_iff_compactSpace.mp hD_closed.isCompact
      have h_inst23 : Subsingleton (H1 D (TrivialInt D)) :=
        subsingleton_H1_of_isAddTorsionFree (fun _ _ ↦ rfl)
      have h_inst24 : Subsingleton (H1 G (DiscreteCoind G D (TrivialInt D))) :=
        (explicitShapiro1 G D (TrivialInt D) hD_closed).toEquiv.subsingleton
      have hcv_mem : (fun g : G ↦ ((c : G → outsideDivisorModule F S) g).toDFinsupp v) ∈
          Z1 G (DiscreteCoind G D (TrivialInt D)) :=
        mem_Z1_iff.mpr
          ⟨(continuous_of_discreteTopology
              (f := fun d : outsideDivisorModule F S ↦ d.toDFinsupp v)).comp
              (mem_Z1_iff.mp c.2).1,
            fun g h ↦ congrArg (fun d ↦ d.toDFinsupp v) ((mem_Z1_iff.mp c.2).2 g h)⟩
      exact mem_B1_iff.mp <| H1pi_eq_zero_iff.mp <|
        Subsingleton.elim (H1pi G (DiscreteCoind G D (TrivialInt D)) ⟨_, hcv_mem⟩) 0
    choose mf hmf using htriv_coord
    let mGlob : outsideDivisorModule F S :=
      ⟨∑ v ∈ suppSet, DFinsupp.single v (mf v)⟩
    refine H1pi_eq_zero_iff.mpr (mem_B1_iff.mpr ⟨mGlob, fun g ↦ ?_⟩)
    ext1
    refine DFinsupp.ext fun v ↦ ?_
    by_cases hv : v ∈ suppSet
    · have hsum_val : mGlob.toDFinsupp v = mf v := by
        change DFinsupp.evalAddMonoidHom v (∑ v' ∈ suppSet, DFinsupp.single v' (mf v')) = mf v
        rw [map_sum, Finset.sum_eq_single v]
        · exact DFinsupp.single_eq_same
        · intro v' _ hne
          exact DFinsupp.single_eq_of_ne hne.symm
        · intro hnot
          exact absurd hv hnot
      rw [outsideDivisorModule.toDFinsupp_sub, DFinsupp.sub_apply,
        outsideDivisorModule.toDFinsupp_smul_apply, hsum_val]
      exact hmf v g
    · have hsum_zero : mGlob.toDFinsupp v = 0 := by
        change DFinsupp.evalAddMonoidHom v (∑ v' ∈ suppSet, DFinsupp.single v' (mf v')) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun v' hv' ↦
          DFinsupp.single_eq_of_ne (fun heq ↦ hv (heq ▸ hv'))
      rw [outsideDivisorModule.toDFinsupp_sub, DFinsupp.sub_apply,
        outsideDivisorModule.toDFinsupp_smul_apply, hsum_zero, smul_zero, sub_zero,
        hzero_off g v hv]


/-- Equivariant projection from $D_{\notin S}(F_S)$ onto its $v$-summand ($v \notin S$). -/
@[expose]
def outsideDivisorEvalHom (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    outsideDivisorModule F S →+[unramifiedOutsideGaloisGroup F S] DiscreteCoind
        (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1) (TrivialInt
            (outsideDecompSubgroup F S v.1)) where
  toFun d := d.toDFinsupp v
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equivariant inclusion of the $v$-summand ($v \notin S$) into $D_{\notin S}(F_S)$. -/
@[expose]
def outsideDivisorSingleHom (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [DecidableEq {v : HeightOneSpectrum (𝓞 F) // v ∉ S}]
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1) (TrivialInt
        (outsideDecompSubgroup F S v.1)) →+[unramifiedOutsideGaloisGroup F S] outsideDivisorModule F
            S where
  toFun f := ⟨DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind
      (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1) (TrivialInt
          (outsideDecompSubgroup F S w.1))) v f⟩
  map_zero' := outsideDivisorModule.ext <|
    DFinsupp.single_zero (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1)
        (TrivialInt (outsideDecompSubgroup F S w.1))) v
  map_add' a b := outsideDivisorModule.ext <| by
    rw [outsideDivisorModule.toDFinsupp_add]
    exact DFinsupp.single_add (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1)
        (TrivialInt (outsideDecompSubgroup F S w.1))) v a b
  map_smul' g f := by
    ext1
    refine DFinsupp.ext fun v' ↦ ?_
    by_cases hvv : v' = v
    · subst hvv
      change DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind
          (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1) (TrivialInt
              (outsideDecompSubgroup F S w.1))) v' (g • f) v' =
        g • (DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind
            (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1) (TrivialInt
                (outsideDecompSubgroup F S w.1))) v' f v')
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · change DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind
        (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1) (TrivialInt
            (outsideDecompSubgroup F S w.1))) v (g • f) v' =
        g • (DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind
            (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1) (TrivialInt
                (outsideDecompSubgroup F S w.1))) v f v')
      rw [DFinsupp.single_eq_of_ne hvv, DFinsupp.single_eq_of_ne hvv, smul_zero]

/-- Shapiro coordinate projection $H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S)) \to
H^2_{\mathrm{cont}}(D_v, \mathbb{Z})$ at $v \notin S$. -/
@[expose]
def outsideDivisorCoordH2 (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S) →+
      H2 (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) :=
  (explicitShapiro2 (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1)
    (TrivialInt (outsideDecompSubgroup F S v.1))
    (isClosed_outsideDecompSubgroup F S v.1)).toAddMonoidHom.comp
    (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)
      (outsideDivisorEvalHom F S v) continuous_of_discreteTopology)

/-- Every class in $H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$ has finitely supported
Shapiro coordinates outside $S$. -/
theorem hasFiniteSupport_outsideDivisorCoordH2 (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (z : H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)) :
    {v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} | outsideDivisorCoordH2 F S v z ≠ 0}.Finite := by
  classical
  let G := unramifiedOutsideGaloisGroup F S
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    have hfin : (Set.range (c : G × G → outsideDivisorModule F S)).Finite :=
      ((IsLocallyConstant.iff_continuous _).mpr (mem_Z2_iff.mp c.2).1).range_finite
    let suppSet := hfin.toFinset.biUnion (fun d ↦ d.toDFinsupp.support)
    refine suppSet.finite_toSet.subset fun v hv ↦ ?_
    by_contra hnot
    apply hv
    have hc0 : explicitCoeff2 G (outsideDivisorModule F S) (outsideDivisorEvalHom F S v)
        continuous_of_discreteTopology (c : H2 G (outsideDivisorModule F S)) = 0 := by
      rw [explicitCoeff2_mk]
      refine H2pi_eq_zero_iff.mpr (mem_B2_iff'.mpr ⟨0, continuous_const, fun g h ↦ ?_⟩)
      simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero]
      have hp0 : ((c : G × G → outsideDivisorModule F S) (g, h)).toDFinsupp v = 0 := by
        by_contra hne
        exact hnot (Finset.mem_biUnion.mpr
          ⟨(c : G × G → _) (g, h), hfin.mem_toFinset.mpr ⟨(g, h), rfl⟩,
            DFinsupp.mem_support_iff.mpr hne⟩)
      exact ((cocyclesMap2_apply G (outsideDivisorModule F S) G (DiscreteCoind
          (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1) (TrivialInt
              (outsideDecompSubgroup F S v.1)))
        (ContinuousMonoidHom.id G) (outsideDivisorEvalHom F S v).toAddMonoidHom
        continuous_of_discreteTopology (fun g' d ↦ (outsideDivisorEvalHom F S v).map_smul g' d)
        c g h).trans hp0).symm
    change (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
      (TrivialInt (outsideDecompSubgroup F S v.1))
      (isClosed_outsideDecompSubgroup F S v.1))
      (explicitCoeff2 G (outsideDivisorModule F S) (outsideDivisorEvalHom F S v)
        continuous_of_discreteTopology (c : H2 G (outsideDivisorModule F S))) = 0
    rw [hc0]
    exact (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
      (TrivialInt (outsideDecompSubgroup F S v.1))
      (isClosed_outsideDecompSubgroup F S v.1)).map_zero

/-- Forward additive homomorphism for `outsideDivisorH2Equiv`. -/
@[expose]
def outsideDivisorH2Fwd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S) →+
      Π₀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        H2 (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) := by
  classical
  exact
    { toFun := fun z ↦ DFinsupp.ofSupportFinite
        (fun v ↦ outsideDivisorCoordH2 F S v z) (hasFiniteSupport_outsideDivisorCoordH2 F S z)
      map_zero' := DFinsupp.ext fun v ↦ by
        rw [DFinsupp.ofSupportFinite_apply, DFinsupp.zero_apply]
        exact (outsideDivisorCoordH2 F S v).map_zero
      map_add' := fun x y ↦ DFinsupp.ext fun v ↦ by
        rw [DFinsupp.ofSupportFinite_apply, DFinsupp.add_apply,
          DFinsupp.ofSupportFinite_apply, DFinsupp.ofSupportFinite_apply]
        exact (outsideDivisorCoordH2 F S v).map_add x y }

/-- Pointwise evaluation of `outsideDivisorH2Fwd`. -/
@[scoped simp]
theorem outsideDivisorH2Fwd_apply (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    (z : H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    outsideDivisorH2Fwd F S z v = outsideDivisorCoordH2 F S v z := by
  classical
  exact DFinsupp.ofSupportFinite_apply
    (fun w ↦ outsideDivisorCoordH2 F S w z) (hasFiniteSupport_outsideDivisorCoordH2 F S z) v

/-- Injectivity of `outsideDivisorH2Fwd`. -/
theorem injective_outsideDivisorH2Fwd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Function.Injective (outsideDivisorH2Fwd F S) := by
  classical
  let G := unramifiedOutsideGaloisGroup F S
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    have hfin : (Set.range (c : G × G → outsideDivisorModule F S)).Finite :=
      ((IsLocallyConstant.iff_continuous _).mpr (mem_Z2_iff.mp c.2).1).range_finite
    let suppSet := hfin.toFinset.biUnion (fun d ↦ d.toDFinsupp.support)
    have hzero_off : ∀ (p : G × G) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}),
        v ∉ suppSet → ((c : G × G → outsideDivisorModule F S) p).toDFinsupp v = 0 := by
      intro p v hv
      by_contra hne
      exact hv (Finset.mem_biUnion.mpr
        ⟨(c : G × G → _) p, hfin.mem_toFinset.mpr ⟨p, rfl⟩,
          DFinsupp.mem_support_iff.mpr hne⟩)
    have hcob_v : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        ∃ u : G → DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1)
            (TrivialInt (outsideDecompSubgroup F S v.1)),
          Continuous u ∧ ∀ g h : G,
            g • u h - u (g * h) + u g =
              ((c : G × G → outsideDivisorModule F S) (g, h)).toDFinsupp v := by
      intro v
      have hcv0 : outsideDivisorCoordH2 F S v (c : H2 G (outsideDivisorModule F S)) = 0 := by
        have h1 : outsideDivisorH2Fwd F S (c : H2 G (outsideDivisorModule F S)) v = 0 := by
          rw [hz, DFinsupp.zero_apply]
        exact (outsideDivisorH2Fwd_apply F S _ v).symm.trans h1
      have heval0 : explicitCoeff2 G (outsideDivisorModule F S) (outsideDivisorEvalHom F S v)
          continuous_of_discreteTopology (c : H2 G (outsideDivisorModule F S)) = 0 :=
        (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
          (TrivialInt (outsideDecompSubgroup F S v.1))
          (isClosed_outsideDecompSubgroup F S v.1)).injective
          (hcv0.trans
            (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
              (TrivialInt (outsideDecompSubgroup F S v.1))
              (isClosed_outsideDecompSubgroup F S v.1)).map_zero.symm)
      rw [explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at heval0
      obtain ⟨u, hu_cont, hu⟩ := heval0
      refine ⟨u, hu_cont, fun g h ↦ (hu g h).trans ?_⟩
      exact cocyclesMap2_apply G (outsideDivisorModule F S) G (DiscreteCoind
          (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1) (TrivialInt
              (outsideDecompSubgroup F S v.1)))
        (ContinuousMonoidHom.id G) (outsideDivisorEvalHom F S v).toAddMonoidHom
        continuous_of_discreteTopology (fun g' d ↦ (outsideDivisorEvalHom F S v).map_smul g' d)
        c g h
    choose uf huf_cont huf_eq using hcob_v
    let uGlob : G → outsideDivisorModule F S :=
      fun g ↦ ∑ v ∈ suppSet, outsideDivisorSingleHom F S v (uf v g)
    have huGlob_cont : Continuous uGlob :=
      continuous_finsetSum suppSet fun v _ ↦
        (continuous_of_discreteTopology (f := outsideDivisorSingleHom F S v)).comp (huf_cont v)
    let toDFHom : outsideDivisorModule F S →+
        (Π₀ w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
            DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S w.1)
                (TrivialInt (outsideDecompSubgroup F S w.1))) :=
      { toFun := outsideDivisorModule.toDFinsupp
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have huGlob_df : ∀ x : G, (uGlob x).toDFinsupp =
        ∑ v' ∈ suppSet, DFinsupp.single (β := fun w : {v :
            HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind (unramifiedOutsideGaloisGroup F S)
                (outsideDecompSubgroup F S w.1) (TrivialInt (outsideDecompSubgroup F S w.1))) v' (uf
                    v' x) := fun x ↦
      map_sum toDFHom (fun v' ↦ outsideDivisorSingleHom F S v' (uf v' x)) suppSet
    refine H2pi_eq_zero_iff.mpr (mem_B2_iff'.mpr ⟨uGlob, huGlob_cont, fun g h ↦ ?_⟩)
    ext1
    refine DFinsupp.ext fun v ↦ ?_
    by_cases hv : v ∈ suppSet
    · have hval_u : ∀ x : G, (uGlob x).toDFinsupp v = uf v x := fun x ↦ by
        rw [huGlob_df x]
        change DFinsupp.evalAddMonoidHom v
          (∑ v' ∈ suppSet, DFinsupp.single (β := fun w : {v :
              HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind (unramifiedOutsideGaloisGroup F S)
                  (outsideDecompSubgroup F S w.1) (TrivialInt (outsideDecompSubgroup F S w.1))) v'
                      (uf v' x)) = uf v x
        rw [map_sum, Finset.sum_eq_single v]
        · exact DFinsupp.single_eq_same
        · intro v' _ hne
          exact DFinsupp.single_eq_of_ne hne.symm
        · intro hnot
          exact absurd hv hnot
      rw [outsideDivisorModule.toDFinsupp_add, outsideDivisorModule.toDFinsupp_sub,
        DFinsupp.add_apply, DFinsupp.sub_apply,
        outsideDivisorModule.toDFinsupp_smul_apply, hval_u h, hval_u (g * h), hval_u g]
      exact huf_eq v g h
    · have hval_zero : ∀ x : G, (uGlob x).toDFinsupp v = 0 := fun x ↦ by
        rw [huGlob_df x]
        change DFinsupp.evalAddMonoidHom v
          (∑ v' ∈ suppSet, DFinsupp.single (β := fun w : {v :
              HeightOneSpectrum (𝓞 F) // v ∉ S} ↦ DiscreteCoind (unramifiedOutsideGaloisGroup F S)
                  (outsideDecompSubgroup F S w.1) (TrivialInt (outsideDecompSubgroup F S w.1))) v'
                      (uf v' x)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun v' hv' ↦
          DFinsupp.single_eq_of_ne (fun heq ↦ hv (heq ▸ hv'))
      rw [outsideDivisorModule.toDFinsupp_add, outsideDivisorModule.toDFinsupp_sub,
        DFinsupp.add_apply, DFinsupp.sub_apply,
        outsideDivisorModule.toDFinsupp_smul_apply, hval_zero h, hval_zero (g * h),
        hval_zero g, smul_zero, sub_zero, add_zero, hzero_off (g, h) v hv]

private theorem explicitCoeff2_evalHom_singleHom_same {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [DecidableEq {v : HeightOneSpectrum (𝓞 F) // v ∉ S}]
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S})
    (z : H2 (unramifiedOutsideGaloisGroup F S)
      (DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1)))) :
    explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)
      (outsideDivisorEvalHom F S v) continuous_of_discreteTopology
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) _
        (outsideDivisorSingleHom F S v) continuous_of_discreteTopology z) = z := by
  let G := unramifiedOutsideGaloisGroup F S
  let Mv := DiscreteCoind G (outsideDecompSubgroup F S v.1)
    (TrivialInt (outsideDecompSubgroup F S v.1))
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk]
    refine congrArg (H2pi G Mv) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    refine (cocyclesMap2_apply G (outsideDivisorModule F S) G Mv (ContinuousMonoidHom.id G)
      (outsideDivisorEvalHom F S v).toAddMonoidHom continuous_of_discreteTopology _ _ g h).trans ?_
    refine (congrArg (outsideDivisorEvalHom F S v)
      (cocyclesMap2_apply G Mv G (outsideDivisorModule F S) (ContinuousMonoidHom.id G)
        (outsideDivisorSingleHom F S v).toAddMonoidHom continuous_of_discreteTopology _ c
        g h)).trans ?_
    change DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      DiscreteCoind G (outsideDecompSubgroup F S w.1)
        (TrivialInt (outsideDecompSubgroup F S w.1))) v (c.1 (g, h)) v = c.1 (g, h)
    exact DFinsupp.single_eq_same

private theorem explicitCoeff2_evalHom_singleHom_of_ne {F : Type u} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) [DecidableEq {v : HeightOneSpectrum (𝓞 F) // v ∉ S}]
    {v v' : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}} (hvv : v' ≠ v)
    (z : H2 (unramifiedOutsideGaloisGroup F S)
      (DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S v'.1)
        (TrivialInt (outsideDecompSubgroup F S v'.1)))) :
    explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)
      (outsideDivisorEvalHom F S v) continuous_of_discreteTopology
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) _
        (outsideDivisorSingleHom F S v') continuous_of_discreteTopology z) = 0 := by
  let G := unramifiedOutsideGaloisGroup F S
  let Mv := DiscreteCoind G (outsideDecompSubgroup F S v.1)
    (TrivialInt (outsideDecompSubgroup F S v.1))
  let Mv' := DiscreteCoind G (outsideDecompSubgroup F S v'.1)
    (TrivialInt (outsideDecompSubgroup F S v'.1))
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff2_mk, explicitCoeff2_mk]
    refine H2pi_eq_zero_iff.mpr (mem_B2_iff'.mpr ⟨0, continuous_const, fun g h ↦ ?_⟩)
    simp only [Pi.zero_apply, smul_zero, sub_zero, add_zero]
    refine Eq.symm ((cocyclesMap2_apply G (outsideDivisorModule F S) G Mv
      (ContinuousMonoidHom.id G) (outsideDivisorEvalHom F S v).toAddMonoidHom
      continuous_of_discreteTopology _ _ g h).trans ?_)
    refine (congrArg (outsideDivisorEvalHom F S v)
      (cocyclesMap2_apply G Mv' G (outsideDivisorModule F S) (ContinuousMonoidHom.id G)
        (outsideDivisorSingleHom F S v').toAddMonoidHom continuous_of_discreteTopology _ c
        g h)).trans ?_
    change DFinsupp.single (β := fun w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      DiscreteCoind G (outsideDecompSubgroup F S w.1)
        (TrivialInt (outsideDecompSubgroup F S w.1))) v' (c.1 (g, h)) v = 0
    exact DFinsupp.single_eq_of_ne (Ne.symm hvv)

/-- Surjectivity of `outsideDivisorH2Fwd`. -/
theorem surjective_outsideDivisorH2Fwd (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (outsideDivisorH2Fwd F S) := by
  classical
  let G := unramifiedOutsideGaloisGroup F S
  intro y
  let liftAt (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) : H2 G (outsideDivisorModule F S) :=
    explicitCoeff2 G (DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S
        v.1) (TrivialInt (outsideDecompSubgroup F S v.1))) (outsideDivisorSingleHom F S v)
      continuous_of_discreteTopology
      ((explicitShapiro2 G (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))
        (isClosed_outsideDecompSubgroup F S v.1)).symm (y v))
  refine ⟨∑ v ∈ y.support, liftAt v, ?_⟩
  refine DFinsupp.ext fun v ↦ ?_
  let evalAt :
      (Π₀ w : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        H2 (outsideDecompSubgroup F S w.1) (TrivialInt (outsideDecompSubgroup F S w.1))) →+
      H2 (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) :=
    { toFun := fun x ↦ x v
      map_zero' := by simp only [DFinsupp.zero_apply]
      map_add' := fun x₁ x₂ ↦ DFinsupp.add_apply x₁ x₂ v }
  change evalAt (outsideDivisorH2Fwd F S (∑ v' ∈ y.support, liftAt v')) = y v
  rw [map_sum (outsideDivisorH2Fwd F S), map_sum evalAt]
  have hterm_same : evalAt (outsideDivisorH2Fwd F S (liftAt v)) = y v := by
    change outsideDivisorH2Fwd F S (liftAt v) v = y v
    rw [outsideDivisorH2Fwd_apply]
    exact (congrArg
      (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))
        (isClosed_outsideDecompSubgroup F S v.1))
      (explicitCoeff2_evalHom_singleHom_same S v _)).trans
      ((explicitShapiro2 G (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))
        (isClosed_outsideDecompSubgroup F S v.1)).apply_symm_apply (y v))
  have hterm_ne : ∀ v' : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
      v' ≠ v → evalAt (outsideDivisorH2Fwd F S (liftAt v')) = 0 := by
    intro v' hvv
    change outsideDivisorH2Fwd F S (liftAt v') v = 0
    rw [outsideDivisorH2Fwd_apply]
    exact (congrArg
      (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))
        (isClosed_outsideDecompSubgroup F S v.1))
      (explicitCoeff2_evalHom_singleHom_of_ne S hvv _)).trans
      (explicitShapiro2 G (outsideDecompSubgroup F S v.1)
        (TrivialInt (outsideDecompSubgroup F S v.1))
        (isClosed_outsideDecompSubgroup F S v.1)).map_zero
  by_cases hvs : v ∈ y.support
  · rw [Finset.sum_eq_single v]
    · exact hterm_same
    · intro v' _ hne
      exact hterm_ne v' hne
    · intro hnot
      exact absurd hvs hnot
  · refine (Finset.sum_eq_zero fun v' hv' ↦ ?_).trans (DFinsupp.notMem_support_iff.mp hvs).symm
    exact hterm_ne v' (fun heq ↦ hvs (heq ▸ hv'))

/-- Direct-sum Shapiro decomposition
$H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S)) \simeq_+
\bigoplus_{v \notin S} H^2_{\mathrm{cont}}(D_v, \mathbb{Z})$. -/
@[expose]
def outsideDivisorH2Equiv (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S) ≃+
      Π₀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S},
        H2 (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) :=
  AddEquiv.ofBijective (outsideDivisorH2Fwd F S)
    ⟨injective_outsideDivisorH2Fwd F S, surjective_outsideDivisorH2Fwd F S⟩

/-- Pointwise coordinate formula for `outsideDivisorH2Equiv`. -/
@[scoped simp]
theorem outsideDivisorH2Equiv_apply {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (z : H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    outsideDivisorH2Equiv F S z v = outsideDivisorCoordH2 F S v z :=
  outsideDivisorH2Fwd_apply F S z v

private theorem outsideDivisorCoord_mem_Z2 {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (c : Z2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    (fun p : outsideDecompSubgroup F S v.1 × outsideDecompSubgroup F S v.1 ↦
      ((c : unramifiedOutsideGaloisGroup F S × unramifiedOutsideGaloisGroup F S →
        outsideDivisorModule F S) (p.1.1, p.2.1)).toDFinsupp v 1) ∈
      Z2 (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) :=
  mem_Z2_iff.mpr
    ⟨(DiscreteCoind.continuous_apply _ _ _ 1).comp <|
        (continuous_of_discreteTopology
          (f := fun d : outsideDivisorModule F S ↦ d.toDFinsupp v)).comp <|
          (mem_Z2_iff.mp c.2).1.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd)),
      fun g h j ↦ by
        have hcoc := congrArg (fun d : outsideDivisorModule F S ↦ d.toDFinsupp v 1)
          ((mem_Z2_iff.mp c.2).2 g.1 h.1 j.1)
        simp only [outsideDivisorModule.toDFinsupp_add, DFinsupp.add_apply,
          outsideDivisorModule.toDFinsupp_smul_apply, DiscreteCoind.coe_add,
          Pi.add_apply, DiscreteCoind.coe_smul, one_mul, DiscreteCoind.apply_coe] at hcoc
        exact hcoc⟩

/-- Explicit cocycle formula for `outsideDivisorH2Equiv`. -/
theorem outsideDivisorH2Equiv_mk_apply {F : Type u} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (c : Z2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S))
    (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
    outsideDivisorH2Equiv F S
      (c : H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)) v =
      H2pi (outsideDecompSubgroup F S v.1) (TrivialInt (outsideDecompSubgroup F S v.1))
        ⟨fun p ↦
          ((c : unramifiedOutsideGaloisGroup F S × unramifiedOutsideGaloisGroup F S →
            outsideDivisorModule F S) (p.1.1, p.2.1)).toDFinsupp v 1,
          by exact outsideDivisorCoord_mem_Z2 c v⟩ := by
  rw [outsideDivisorH2Equiv_apply]
  dsimp only [outsideDivisorCoordH2, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [explicitCoeff2_mk, explicitShapiro2_apply, explicitShapiroMap2_mk]
  refine congrArg (H2pi _ _) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
  exact (shapiroCocycles2_apply _ _ _ _ g h).trans
    (congrArg (fun f : DiscreteCoind (unramifiedOutsideGaloisGroup F S) (outsideDecompSubgroup F S
        v.1) (TrivialInt (outsideDecompSubgroup F S v.1)) ↦ f 1)
      (cocyclesMap2_apply _ _ _ _ _ _ _ _ c g.1 h.1))

/-- Every $\ell$-primary class in $H^1_{\mathrm{cont}}(G_{F, S}, Q_S(F))$ vanishes when
`primesAboveSet F ℓ ⊆ S`. -/
theorem pow_nsmul_h1_sClosureQuotient_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {k : ℕ}
    {z : H1 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)}
    (hz : (ℓ ^ k) • z = 0) : z = 0 := by
  let ses := sClosureClassCokerShortExact F S
  have h_inst25 : Subsingleton (H1 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)) :=
    subsingleton_h1_outsideDivisorModule F S
  have hz_ker : z ∈ (explicitCoeff1 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
      ses.inclDistribMulActionHom continuous_of_discreteTopology).ker :=
    Subsingleton.elim _ 0
  rw [← ses.explicitLongExact_H1A] at hz_ker
  obtain ⟨c, rfl⟩ := hz_ker
  obtain ⟨q, _, hcop, hqc_val⟩ := exists_coprime_nsmul_sClosureClassCoker_eq_zero hSℓ c.1
  have hqc : q • c = 0 := Subtype.ext hqc_val
  have hqz : q • ses.explicitDelta0 c = 0 := by
    rw [← map_nsmul, hqc, map_zero]
  exact eq_zero_of_coprime_nsmul_eq_zero (hcop.pow_left k) hz hqz

/-- Every continuous $1$-cocycle class in $H^1_{\mathrm{cont}}(G_{F, S}, Q_{\mathrm{cl}, S}(F))$
is annihilated by a positive integer coprime to $\ell$. -/
private theorem exists_coprime_nsmul_h1_classCoker_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S)
    (x : H1 (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S)) :
    ∃ q : ℕ, 0 < q ∧ Nat.Coprime ℓ q ∧ q • x = 0 := by
  classical
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    have hfin :
        (Set.range (f : unramifiedOutsideGaloisGroup F S → sClosureClassCoker F S)).Finite :=
      ((IsLocallyConstant.iff_continuous _).mpr (mem_Z1_iff.mp f.2).1).range_finite
    have hex : ∀ a : sClosureClassCoker F S,
        ∃ q : ℕ, 0 < q ∧ Nat.Coprime ℓ q ∧ q • a = 0 :=
      fun a ↦ exists_coprime_nsmul_sClosureClassCoker_eq_zero hSℓ a
    choose qf hqf_pos hqf_cop hqf_ann using hex
    let qTot : ℕ := ∏ a ∈ hfin.toFinset, qf a
    have hqTot_pos : 0 < qTot := Finset.prod_pos fun a _ ↦ hqf_pos a
    have hqTot_cop : Nat.Coprime ℓ qTot :=
      Nat.coprime_prod_right_iff.mpr fun a _ ↦ hqf_cop a
    refine ⟨qTot, hqTot_pos, hqTot_cop, ?_⟩
    have hf0 : qTot • f = 0 := Subtype.ext <| funext fun g ↦ by
      change qTot • (f : unramifiedOutsideGaloisGroup F S → sClosureClassCoker F S) g = 0
      have hmem : (f : unramifiedOutsideGaloisGroup F S → sClosureClassCoker F S) g ∈
          hfin.toFinset := hfin.mem_toFinset.mpr ⟨g, rfl⟩
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem qf hmem
      dsimp only [qTot]
      rw [hr, mul_comm, mul_nsmul',
        hqf_ann ((f : unramifiedOutsideGaloisGroup F S → sClosureClassCoker F S) g), smul_zero]
    change qTot • (f : H1 (unramifiedOutsideGaloisGroup F S) (sClosureClassCoker F S)) = 0
    rw [← QuotientAddGroup.mk_nsmul, hf0, QuotientAddGroup.mk_zero]

/-- Injectivity of $H^2_{\mathrm{cont}}(G_{F, S}, Q_S(F)) \to
H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))$ on $\ell$-primary torsion when
`primesAboveSet F ℓ ⊆ S`. -/
theorem sClosureQuotientH2_to_outsideDivisor_injective_on_pPrimary {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {k : ℕ}
    {y : H2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)}
    (hy_tors : (ℓ ^ k) • y = 0)
    (hy_zero : explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
      (sClosureToDivisorHom F S) continuous_of_discreteTopology y = 0) :
    y = 0 := by
  let ses := sClosureClassCokerShortExact F S
  have hincl_eq : ses.inclDistribMulActionHom = sClosureToDivisorHom F S :=
    DistribMulActionHom.ext fun q ↦ ses.inclDistribMulActionHom_apply q
  have hy_ker : y ∈ (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
      ses.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
    rw [AddMonoidHom.mem_ker, hincl_eq]
    exact hy_zero
  rw [← ses.explicitLongExact_H2A] at hy_ker
  obtain ⟨x, rfl⟩ := hy_ker
  obtain ⟨q, _, hcop, hqx⟩ := exists_coprime_nsmul_h1_classCoker_eq_zero hSℓ x
  have hqy : q • ses.explicitDelta1 x = 0 := by
    rw [← map_nsmul, hqx, map_zero]
  exact eq_zero_of_coprime_nsmul_eq_zero (hcop.pow_left k) hy_tors hqy

/-- Surjectivity of $H^2_{\mathrm{cont}}(G_{F, S}, Q_S(F))[\ell^k] \to
H^2_{\mathrm{cont}}(G_{F, S}, D_{\notin S}(F_S))[\ell^k]$ when `primesAboveSet F ℓ ⊆ S`. -/
theorem exists_sClosureQuotientH2_of_outsideDivisor_pPrimary {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) {k : ℕ}
    {w : H2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)}
    (hw_tors : (ℓ ^ k) • w = 0) :
    ∃ y : H2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S),
      (ℓ ^ k) • y = 0 ∧
        explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
          (sClosureToDivisorHom F S) continuous_of_discreteTopology y = w := by
  let ses := sClosureClassCokerShortExact F S
  have hincl_eq : ses.inclDistribMulActionHom = sClosureToDivisorHom F S :=
    DistribMulActionHom.ext fun q ↦ ses.inclDistribMulActionHom_apply q
  let projH2 := explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (outsideDivisorModule F S)
    ses.projDistribMulActionHom continuous_of_discreteTopology
  have hproj_tors : (ℓ ^ k) • projH2 w = 0 := by
    rw [← map_nsmul, hw_tors, map_zero]
  have hw_ker : w ∈ projH2.ker :=
    ellPow_nsmul_h2_classCoker_eq_zero hSℓ hproj_tors
  rw [← ses.explicitLongExact_H2B] at hw_ker
  obtain ⟨y₀, hy₀⟩ := hw_ker
  have hy₀_ker : (ℓ ^ k) • y₀ ∈
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
        ses.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
    change explicitCoeff2 _ _ ses.inclDistribMulActionHom _ ((ℓ ^ k) • y₀) = 0
    rw [map_nsmul, hy₀, hw_tors]
  rw [← ses.explicitLongExact_H2A] at hy₀_ker
  obtain ⟨x₁, hx₁⟩ := hy₀_ker
  obtain ⟨x₀, hx₀⟩ := (bijective_ellPow_nsmul_h1_classCoker F S hSℓ k).2 x₁
  dsimp only at hx₀
  refine ⟨y₀ - ses.explicitDelta1 x₀, ?_, ?_⟩
  · rw [smul_sub, ← map_nsmul, hx₀, hx₁, sub_self]
  · have hdelta_zero : explicitCoeff2 (unramifiedOutsideGaloisGroup F S) (sClosureQuotient F S)
        ses.inclDistribMulActionHom continuous_of_discreteTopology (ses.explicitDelta1 x₀) = 0 := by
      have hmem : ses.explicitDelta1 x₀ ∈ ses.explicitDelta1.range := ⟨x₀, rfl⟩
      rw [ses.explicitLongExact_H2A] at hmem
      exact hmem
    rw [← hincl_eq, map_sub, hy₀, hdelta_zero, sub_zero]

end PaperLib.NumberTheory.Iwasawa
