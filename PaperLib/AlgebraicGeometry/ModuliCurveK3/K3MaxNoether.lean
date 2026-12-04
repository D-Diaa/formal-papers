module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3CurveProjection
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Pencil

/-!
# Max Noether's Theorem for Canonical Linear Systems of Complex Function Fields

For an algebraic function field `F / ℂ` of genus `g ≥ 3` that is not hyperelliptic and any
canonical (Riemann–Roch) divisor `W`, this file proves Max Noether's theorem:
* `canonical_isDivisorBPF` and `canonical_systemField_eq_top`: `|W|` is base-point-free and
  birational (`systemField W = ⊤`).
* `exists_general_canonical_pencil`: there exist `g - 2` distinct places `T` with
  `E = ∑ P ∈ T, P` such that `|W - E|` is a base-point-free pencil (`dim (W - E) = 2`).
* `k3_max_noether_mul`: for every `n ≠ 0`, `L((n + 1) W) ≤ L(W) · L(n W)`.
* `k3_max_noether_pow`: for every `n : ℕ`, `L(n W) ≤ L(W) ^ n`.
* `k3_max_noether_sectionRing`: the canonical section ring `R(F, W)` is generated in degree `1`.
-/

public section

open scoped IntermediateField
open TauCeti AlgebraicGeometry

namespace AlgebraicGeometry.K3Projective

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

/-! ### Section 1: Basepoint-freeness and birationality of the canonical system -/

/-- On a complex function field of genus `g ≥ 1`, any canonical divisor `W` is
base-point-free. -/
lemma canonical_isDivisorBPF (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 1 ≤ g) :
    IsDivisorBPF W := by
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  have hg_eq : g = genus ℂ F := hW.genus_eq hF hex
  have _ := finiteDimensional_riemannRochSpace hF W
  intro P
  have hPdeg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hdimP : Divisor.dim (WeilDivisor.ofPoint P) = 1 :=
    Divisor.dim_ofPoint_eq_one_of_genus_pos hF hex (by omega) hPdeg
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (WeilDivisor.ofPoint P)
  rw [hdimP, Divisor.degree_ofPoint, hPdeg] at hRR
  have hdimW : Divisor.dim W = g := hW.dim_eq hF hex
  have hsub_le : riemannRochSpace (W - WeilDivisor.ofPoint P) ≤ riemannRochSpace W :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P))
  refine lt_of_le_of_ne hsub_le fun heq ↦ ?_
  have hdim_eq : Divisor.dim (W - WeilDivisor.ofPoint P) = Divisor.dim W := by
    rw [Divisor.dim_def, Divisor.dim_def, heq]
  omega

/-- Conorm commutes with binary suprema of divisors. -/
private lemma conorm_sup {K : Type*} [Field K] [Algebra ℂ K] [Algebra K F]
    [IsScalarTower ℂ K F] [FiniteDimensional K F] (D₁ D₂ : Divisor ℂ K) :
    Divisor.conorm ℂ F (D₁ ⊔ D₂) =
      Divisor.conorm ℂ F D₁ ⊔ Divisor.conorm ℂ F D₂ := by
  ext Q
  simp only [Divisor.coeff_conorm, WeilDivisor.coeff_sup]
  have he : (0 : ℤ) ≤ Place.ramificationIdx K Q := by
    exact_mod_cast (Place.ramificationIdx_pos K Q).le
  exact mul_max_of_nonneg _ _ he

/-- On a non-hyperelliptic complex function field of genus `g ≥ 3`, the canonical linear system
is birational (`systemField W = ⊤`). -/
lemma canonical_systemField_eq_top (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 3 ≤ g)
    (hnh : ¬ IsHyperellipticFunctionField ℂ F) :
    systemField W = ⊤ := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  have hg_eq : g = genus ℂ F := hW.genus_eq hF hex
  have hdimW : Divisor.dim W = g := hW.dim_eq hF hex
  have hdegW : Divisor.degree W = 2 * g - 2 := hW.degree_eq hF hex
  have _ := finiteDimensional_riemannRochSpace hF W
  -- Shift `W` to an effective canonical divisor `W'` with `1 ∈ L(W')`.
  obtain ⟨s₀, hs₀, hs₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF W).mp (by omega))
  let u₀ : Fˣ := Units.mk0 s₀ hs₀0
  let W' : Divisor ℂ F := W + Divisor.principal hF u₀
  have hW'_eff : 0 ≤ W' := by
    have := (mem_riemannRochSpace_units_iff hF (z := u₀)).mp hs₀
    simpa [W', add_comm] using this
  have h1_mem : (1 : F) ∈ riemannRochSpace W' := one_mem_riemannRochSpace_iff.mpr hW'_eff
  have hdimW' : Divisor.dim W' = g := by
    have h := Divisor.dim_sub_principal hF u₀⁻¹ W
    rw [Divisor.principal_inv, sub_neg_eq_add] at h
    exact h.trans hdimW
  have hdegW' : Divisor.degree W' = 2 * g - 2 := by
    rw [Divisor.degree_add, Divisor.degree_principal hF u₀, add_zero, hdegW]
  rw [← systemField_add_principal hF W u₀]
  change systemField W' = ⊤
  set K : IntermediateField ℂ F := systemField W'
  by_contra hKtop
  -- Every `f ∈ L(W')` lies in `K` (since `1 ∈ L(W')`), and `dim W' = g ≥ 3` gives a
  -- transcendental element of `K`.
  have hLW'_sub : ∀ f ∈ riemannRochSpace W', f ∈ K := fun f hf ↦ by
    have hmem : f / 1 ∈ K :=
      IntermediateField.subset_adjoin ℂ _ ⟨f, hf, 1, h1_mem, one_ne_zero, rfl⟩
    simpa using hmem
  have _ := finiteDimensional_riemannRochSpace hF W'
  let b : Module.Basis (Fin g) ℂ (riemannRochSpace W') :=
    Module.finBasisOfFinrankEq ℂ (riemannRochSpace W') (by rw [← Divisor.dim_def, hdimW'])
  have hx_tr : ∃ x ∈ K, Transcendental ℂ x := by
    by_contra hnot
    push Not at hnot
    have hle : riemannRochSpace W' ≤ riemannRochSpace (0 : Divisor ℂ F) := by
      intro f hf
      have halg : IsAlgebraic ℂ f := by
        by_contra htr
        exact hnot f (hLW'_sub f hf) htr
      obtain ⟨c, rfl⟩ := (isIntegrallyClosedIn_iff.mp hex).2 halg.isIntegral
      rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hF hex]
      exact ⟨c, rfl⟩
    have _ := finiteDimensional_riemannRochSpace hF (0 : Divisor ℂ F)
    have hfin := Submodule.finrank_mono hle
    rw [← Divisor.dim_def, ← Divisor.dim_def, hdimW',
      Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hfin
    omega
  obtain ⟨x₀, hx₀K, hx₀_tr⟩ := hx_tr
  have _ : FiniteDimensional K F := finiteDimensional_of_transcendental_mem hF K hx₀K hx₀_tr
  have hK : IsFunctionField ℂ K := isFunctionField_intermediateField hF K hx₀K hx₀_tr
  have hexK : IsIntegrallyClosedIn ℂ K := complex_isIntegrallyClosedIn
  set d := Module.finrank K F
  have hd2 : 2 ≤ d := by
    have hd_pos : 0 < d := Module.finrank_pos
    by_contra hd_lt
    have hd1 : d = 1 := by omega
    apply hKtop
    rw [eq_top_iff]
    intro z _
    have hspan : Submodule.span K ({(1 : F)} : Set F) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton one_ne_zero]
      exact hd1.symm
    have hz : z ∈ Submodule.span K ({(1 : F)} : Set F) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    rw [← hc]
    simp [Algebra.smul_def]
  -- Build a divisor `A` on `K` from the poles of the basis of `L(W')` in `K`.
  have hb_ne0 : ∀ i : Fin g, (b i : F) ≠ 0 := fun i h0 ↦
    b.ne_zero i (Subtype.ext h0)
  let uK : Fin g → Kˣ := fun i ↦
    Units.mk0 ⟨(b i : F), hLW'_sub _ (b i).2⟩ (fun h0 ↦ hb_ne0 i (congrArg Subtype.val h0))
  have hne_g : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let A : Divisor ℂ K := Finset.univ.sup' hne_g (fun i : Fin g ↦ Divisor.poles hK (uK i))
  have hA_nonneg : 0 ≤ A :=
    (Divisor.poles_nonneg hK (uK ⟨0, by omega⟩)).trans
      (Finset.le_sup' (fun i : Fin g ↦ Divisor.poles hK (uK i)) (Finset.mem_univ _))
  -- `conorm A ≤ W'` because `conorm (poles uK_i) = poles (b i) ≤ W'` for every `i`.
  have hcon_le : Divisor.conorm ℂ F A ≤ W' := by
    have hsingle : ∀ a : Fin g, Divisor.conorm ℂ F (Divisor.poles hK (uK a)) ≤ W' := fun a ↦ by
      rw [Divisor.conorm_poles ℂ F hK hF (uK a)]
      intro Q
      change WeilDivisor.coeff _ Q ≤ WeilDivisor.coeff W' Q
      rw [Divisor.coeff_poles]
      have h1 := WeilDivisor.coeff_le_coeff hW'_eff Q
      simp only [WeilDivisor.coeff_zero] at h1
      have h2 := (mem_riemannRochSpace_iff_neg_le_ord (hb_ne0 a)).mp (b a).2 Q
      have hord : Q.ord ((Units.map (algebraMap K F : K →* F) (uK a) : Fˣ) : F) = Q.ord (b a : F) :=
        rfl
      rw [hord]
      omega
    have hsup_con : ∀ (s : Finset (Fin g)) (hs : s.Nonempty),
        Divisor.conorm ℂ F (s.sup' hs (fun i ↦ Divisor.poles hK (uK i))) ≤ W' := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hsingle a
      | cons a t hat ht ih =>
        rw [Finset.sup'_cons ht, conorm_sup]
        exact sup_le (hsingle a) ih
    exact hsup_con Finset.univ hne_g
  -- `g ≤ dim_K A` because the `ℂ`-linearly independent elements `uK i` lie in `L_K(A)`.
  have hg_le_dimA : g ≤ Divisor.dim A := by
    have _ := finiteDimensional_riemannRochSpace hK A
    have huK_mem : ∀ i : Fin g, (uK i : K) ∈ riemannRochSpace A := fun i ↦
      riemannRochSpace_mono
        (Finset.le_sup' (fun j : Fin g ↦ Divisor.poles hK (uK j)) (Finset.mem_univ i))
        (mem_riemannRochSpace_poles hK (uK i))
    let fA : Fin g → riemannRochSpace A := fun i ↦ ⟨(uK i : K), huK_mem i⟩
    have hli : LinearIndependent ℂ fA := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcF : ∑ j : Fin g, c j • (b j : F) = 0 := by
        have h1 : (∑ j : Fin g, c j • (fA j : K) : K) = 0 := by
          simpa using congrArg Subtype.val hc
        have h2 := congrArg (algebraMap K F) h1
        simpa [fA, uK, map_sum, map_smul] using h2
      have hcW : ∑ j : Fin g, c j • b j = 0 := by
        apply Subtype.ext
        simpa using hcF
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hcW i
    have hcard := hli.fintype_card_le_finrank
    simpa [Divisor.dim_def] using hcard
  -- `d * deg A ≤ 2g - 2`.
  have hd_degA : (d : ℤ) * Divisor.degree A ≤ 2 * g - 2 := by
    have hcon := Divisor.finrank_mul_degree_conorm (k' := ℂ) (F' := F) hK A
    have h1 : (Module.finrank ℂ ℂ : ℤ) = 1 := by simp
    rw [h1, one_mul] at hcon
    have hle := Divisor.degree_le_of_le hcon_le
    rw [hdegW'] at hle
    linarith
  -- Split on Clifford's range vs high degree on `K`.
  by_cases hclif : Divisor.degree A ≤ 2 * (genus ℂ K : ℤ) - 2
  · have hc := Divisor.two_mul_dim_le_degree_add_two hK hexK
      (Divisor.degree_nonneg hA_nonneg) hclif
    have h2g : 2 * (g : ℤ) - 2 ≤ Divisor.degree A := by omega
    have hmul : (d : ℤ) * (2 * g - 2) ≤ (d : ℤ) * Divisor.degree A :=
      mul_le_mul_of_nonneg_left h2g (by omega)
    nlinarith
  · have hhigh : 2 * (genus ℂ K : ℤ) - 1 ≤ Divisor.degree A := by omega
    have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hK hexK hhigh
    have hdegA_ge : (g : ℤ) - 1 ≤ Divisor.degree A := by omega
    have hd_eq2 : d = 2 := by nlinarith
    have hdegA_eq : Divisor.degree A = (g : ℤ) - 1 := by nlinarith
    have hgK0 : genus ℂ K = 0 := by omega
    -- On genus-0 `K`, pick any place `P₀`; `conorm (ofPoint P₀)` has degree `2` and
    -- `dim ≥ 2`, making `F` hyperelliptic!
    obtain ⟨P₀⟩ := Place.nonempty hK
    have hdegP₀ : Divisor.degree (WeilDivisor.ofPoint P₀) = 1 := by
      rw [Divisor.degree_ofPoint, P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hK]; rfl
    have hdimP₀ : Divisor.dim (WeilDivisor.ofPoint P₀) = 2 := by
      have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
        hK hexK (D := WeilDivisor.ofPoint P₀) (by rw [hdegP₀, hgK0]; omega)
      rw [hdegP₀, hgK0] at h
      omega
    let B : Divisor ℂ F := Divisor.conorm ℂ F (WeilDivisor.ofPoint P₀)
    have hdegB : Divisor.degree B = 2 := by
      have hcon := Divisor.finrank_mul_degree_conorm (k' := ℂ) (F' := F) hK
        (WeilDivisor.ofPoint P₀)
      have h1 : (Module.finrank ℂ ℂ : ℤ) = 1 := by simp
      rw [h1, one_mul, hdegP₀] at hcon
      change Divisor.degree B = (d : ℤ) * 1 at hcon
      omega
    have hdimB : 2 ≤ Divisor.dim B := by
      have _ := finiteDimensional_riemannRochSpace hK (WeilDivisor.ofPoint P₀)
      have _ := finiteDimensional_riemannRochSpace hF B
      let ι : riemannRochSpace (WeilDivisor.ofPoint P₀) →ₗ[ℂ] riemannRochSpace B :=
        { toFun := fun f ↦ ⟨algebraMap K F f.1,
            (mem_riemannRochSpace_algebraMap_iff_of_coeff_eq hF
              (Divisor.coeff_conorm ℂ F (WeilDivisor.ofPoint P₀)) f.1).mpr f.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c f ↦ Subtype.ext (by simp [Algebra.smul_def]) }
      have hinj : Function.Injective ι := fun f₁ f₂ h ↦
        Subtype.ext ((algebraMap K F).injective
          (congrArg (fun x : riemannRochSpace B ↦ (x : F)) h))
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [← Divisor.dim_def, ← Divisor.dim_def, hdimP₀] at hle
      exact hle
    exact hnh
      ((isHyperellipticFunctionField_iff_two_le_genus_and_exists_degree_eq_two_and_two_le_dim
        hF hex (by norm_num)).mpr ⟨by omega, B, hdegB, hdimB⟩)

/-! ### Section 2: General `(g - 2)`-point canonical pencil -/

/-- For a non-hyperelliptic complex function field of genus `g ≥ 3` and any canonical divisor `W`,
there exist `g - 2` distinct places `T` such that `|W - ∑ P ∈ T, P|` is a base-point-free pencil
of dimension `2`. -/
lemma exists_general_canonical_pencil (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 3 ≤ g)
    (hnh : ¬ IsHyperellipticFunctionField ℂ F) :
    ∃ T : Finset (Place ℂ F), T.card = g - 2 ∧
      IsDivisorBPF (W - ∑ P ∈ T, WeilDivisor.ofPoint P) ∧
      Divisor.dim (W - ∑ P ∈ T, WeilDivisor.ofPoint P) = 2 := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  -- First project `g - 3` times keeping BPF and birationality.
  have hstep : ∀ k ≤ g - 3, ∃ T : Finset (Place ℂ F), T.card = k ∧
      IsDivisorBPF (W - ∑ P ∈ T, WeilDivisor.ofPoint P) ∧
      systemField (W - ∑ P ∈ T, WeilDivisor.ofPoint P) = ⊤ ∧
      Divisor.dim (W - ∑ P ∈ T, WeilDivisor.ofPoint P) = g - k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨∅, by simp, ?_, ?_, ?_⟩
      · simpa using canonical_isDivisorBPF hF hW (by omega)
      · simpa using canonical_systemField_eq_top hF hW hg hnh
      · simpa using hW.dim_eq hF hex
    | succ k ih =>
      obtain ⟨T, hTcard, hTbpf, hTbir, hTdim⟩ := ih (by omega)
      set D := W - ∑ P ∈ T, WeilDivisor.ofPoint P
      obtain ⟨P, hPnotT, hPbpf, hPbir⟩ := exists_birational_projection hF hTbpf (by omega)
        hTbir T.finite_toSet
      have hPnot : P ∉ T := hPnotT
      have hsub :
          W - ∑ Q ∈ insert P T, WeilDivisor.ofPoint Q = D - WeilDivisor.ofPoint P := by
        rw [Finset.sum_insert hPnot]; dsimp only [D]; abel
      refine ⟨insert P T, by rw [Finset.card_insert_of_notMem hPnot, hTcard], ?_, ?_, ?_⟩
      · rwa [hsub]
      · rwa [hsub]
      · have hdimP := dim_sub_ofPoint_eq_of_isDivisorBPF hF hTbpf P
        rw [hsub]; omega
  obtain ⟨T₀, hT₀card, hT₀bpf, hT₀bir, hT₀dim⟩ := hstep (g - 3) le_rfl
  set D₀ := W - ∑ P ∈ T₀, WeilDivisor.ofPoint P
  have hBad_fin : ({P : Place ℂ F | ¬ IsDivisorBPF (D₀ - WeilDivisor.ofPoint P)} ∪
      (T₀ : Set (Place ℂ F))).Finite :=
    (cofinite_isDivisorBPF_sub_ofPoint hF hT₀bpf (by omega) hT₀bir).union T₀.finite_toSet
  obtain ⟨P, hP⟩ := ((infinite_place hF).sdiff hBad_fin).nonempty
  have hPbpf : IsDivisorBPF (D₀ - WeilDivisor.ofPoint P) := by
    by_contra h; exact hP.2 (Or.inl h)
  have hPnotT₀ : P ∉ T₀ := fun h ↦ hP.2 (Or.inr h)
  have hsub :
      W - ∑ Q ∈ insert P T₀, WeilDivisor.ofPoint Q = D₀ - WeilDivisor.ofPoint P := by
    rw [Finset.sum_insert hPnotT₀]; dsimp only [D₀]; abel
  refine ⟨insert P T₀, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hPnotT₀, hT₀card]; omega
  · rwa [hsub]
  · have hdimP := dim_sub_ofPoint_eq_of_isDivisorBPF hF hT₀bpf P
    rw [hsub]; omega

/-! ### Section 3: Max Noether's theorem -/

/-- **Max Noether's multiplication theorem** (uniform in all `n ≥ 1`): for a non-hyperelliptic
complex function field `F / ℂ` of genus `g ≥ 3` and any canonical divisor `W`,
`L((n + 1) W) ≤ L(W) · L(n W)`. -/
theorem k3_max_noether_mul (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 3 ≤ g)
    (hnh : ¬ IsHyperellipticFunctionField ℂ F) (n : ℕ) (hn : n ≠ 0) :
    riemannRochSpace ((n + 1) • W) ≤ riemannRochSpace W * riemannRochSpace (n • W) := by
  classical
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  have hg_eq : g = genus ℂ F := hW.genus_eq hF hex
  obtain ⟨T, hTcard, hWE_bpf, hWE_dim⟩ := exists_general_canonical_pencil hF hW hg hnh
  let E : Divisor ℂ F := ∑ P ∈ T, WeilDivisor.ofPoint P
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun P _ ↦ WeilDivisor.ofPoint_nonneg P
  have hE_coeff : ∀ P : Place ℂ F, E.coeff P = if P ∈ T then 1 else 0 := by
    have hsum : ∀ (S : Finset (Place ℂ F)) (P : Place ℂ F),
        (∑ Q ∈ S, WeilDivisor.ofPoint Q).coeff P = if P ∈ S then 1 else 0 := by
      intro S P
      induction S using Finset.induction_on with
      | empty => simp
      | @insert Q S hQS ih =>
        rw [Finset.sum_insert hQS, WeilDivisor.coeff_add, ih]
        by_cases hPQ : P = Q
        · subst hPQ; simp [WeilDivisor.coeff_ofPoint_self, hQS]
        · simp [WeilDivisor.coeff_ofPoint_of_ne hPQ, hPQ]
    exact hsum T
  have hdegE : Divisor.degree E = (g : ℤ) - 2 := by
    dsimp only [E]
    rw [map_sum]
    have h1 : ∀ P ∈ T, Divisor.degree (WeilDivisor.ofPoint P) = (1 : ℤ) := fun P _ ↦ by
      rw [Divisor.degree_ofPoint,
        P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hTcard]
    omega
  -- Pick a `ℂ`-basis `{s₁, s₂}` of `L(W - E)` and set `K = W + div(s₁)`, `z = s₂ / s₁`.
  have _ := finiteDimensional_riemannRochSpace hF (W - E)
  let bWE : Module.Basis (Fin 2) ℂ (riemannRochSpace (W - E)) :=
    Module.finBasisOfFinrankEq ℂ (riemannRochSpace (W - E)) (by rw [← Divisor.dim_def, hWE_dim])
  let s₁ : F := (bWE 0 : F)
  let s₂ : F := (bWE 1 : F)
  have hs₁0 : s₁ ≠ 0 := fun h0 ↦ bWE.ne_zero 0 (Subtype.ext h0)
  have hs₂0 : s₂ ≠ 0 := fun h0 ↦ bWE.ne_zero 1 (Subtype.ext h0)
  let u₁ : Fˣ := Units.mk0 s₁ hs₁0
  let z : Fˣ := Units.mk0 (s₂ / s₁) (div_ne_zero hs₂0 hs₁0)
  let K : Divisor ℂ F := W + Divisor.principal hF u₁
  have hK : K.IsRiemannRochDivisor g :=
    hW.of_linearlyEquivalent hF
      ((Divisor.linearlyEquivalent_iff hF).mpr
        ⟨u₁⁻¹, by dsimp only [K]; rw [Divisor.principal_inv]; abel⟩)
  have hK_deg : Divisor.degree K = 2 * g - 2 := hK.degree_eq hF hex
  have hK_dim : Divisor.dim K = g := hK.dim_eq hF hex
  have hKE_eq : K - E = (W - E) + Divisor.principal hF u₁ := by dsimp only [K]; abel
  have hKE_bpf : IsDivisorBPF (K - E) := by
    rw [hKE_eq]; exact (isDivisorBPF_add_principal hF (W - E) u₁).mpr hWE_bpf
  have hKE_dim : Divisor.dim (K - E) = 2 := by
    rw [hKE_eq]
    have h := Divisor.dim_sub_principal hF u₁⁻¹ (W - E)
    rw [Divisor.principal_inv, sub_neg_eq_add] at h
    exact h.trans hWE_dim
  have hKE_nonneg : 0 ≤ K - E := by
    have := (mem_riemannRochSpace_units_iff hF (z := u₁)).mp (bWE 0).2
    simpa [hKE_eq, add_comm] using this
  have h1_KE : (1 : F) ∈ riemannRochSpace (K - E) := one_mem_riemannRochSpace_iff.mpr hKE_nonneg
  have hz_KE : (z : F) ∈ riemannRochSpace (K - E) := by
    have h := mul_mem_riemannRochSpace_sub_principal hF u₁⁻¹ (bWE 1).2
    rw [Divisor.principal_inv, sub_neg_eq_add, ← hKE_eq] at h
    have heq : ((u₁⁻¹ : Fˣ) : F) * (bWE 1 : F) = (z : F) := by
      change s₁⁻¹ * s₂ = s₂ / s₁; ring
    rwa [heq] at h
  -- `1` and `z` are linearly independent, hence span `L(K - E)`.
  have h1z_span : Submodule.span ℂ ({(1 : F), (z : F)} : Set F) = riemannRochSpace (K - E) := by
    have _ := finiteDimensional_riemannRochSpace hF (K - E)
    have hle : Submodule.span ℂ ({(1 : F), (z : F)} : Set F) ≤ riemannRochSpace (K - E) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact h1_KE
      · exact hz_KE
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← Divisor.dim_def, hKE_dim]
    have hli : LinearIndependent ℂ ![((1 : F)), (z : F)] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 • (1 : F) + c 1 • (s₂ / s₁) = 0 := by
        simpa [Fin.sum_univ_two, z] using hc
      have hmul : c 0 • s₁ + c 1 • s₂ = 0 := by
        have h1 := congrArg (· * s₁) h0
        simp only [add_mul, zero_mul, Algebra.smul_def, mul_one, mul_assoc,
          div_mul_cancel₀ _ hs₁0] at h1
        simpa [Algebra.smul_def] using h1
      have hcW : ∑ j : Fin 2, c j • bWE j = 0 := by
        apply Subtype.ext
        simpa [Fin.sum_univ_two, s₁, s₂] using hmul
      exact Fintype.linearIndependent_iff.mp bWE.linearIndependent c hcW i
    have hrange : Set.range ![((1 : F)), (z : F)] = ({(1 : F), (z : F)} : Set F) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  -- Deduce `Divisor.poles hF z = K - E` on the nose from BPF of `K - E`!
  have hpoles_eq : Divisor.poles hF z = K - E := by
    ext Q
    rw [Divisor.coeff_poles]
    have hnn : 0 ≤ (K - E).coeff Q := WeilDivisor.coeff_le_coeff hKE_nonneg Q
    have hzQ : -(K - E).coeff Q ≤ Q.ord (z : F) :=
      (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp hz_KE Q
    have hle : (-Q.ord (z : F) ⊔ 0) ≤ (K - E).coeff Q := by omega
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hsub_le : riemannRochSpace (K - E) ≤
        riemannRochSpace (K - E - WeilDivisor.ofPoint Q) := by
      rw [← h1z_span, Submodule.span_le]
      rintro _ (rfl | rfl)
      · change (1 : F) ∈ riemannRochSpace (K - E - WeilDivisor.ofPoint Q)
        rw [one_mem_riemannRochSpace_iff]
        intro R
        change 0 ≤ (K - E - WeilDivisor.ofPoint Q).coeff R
        by_cases hRQ : R = Q
        · subst hRQ; rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
        · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hRQ, sub_zero]
          exact WeilDivisor.coeff_le_coeff hKE_nonneg R
      · change (z : F) ∈ riemannRochSpace (K - E - WeilDivisor.ofPoint Q)
        rw [mem_riemannRochSpace_iff_neg_le_ord z.ne_zero]
        intro R
        by_cases hRQ : R = Q
        · subst hRQ; rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self]; omega
        · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hRQ, sub_zero]
          exact (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp hz_KE R
    exact (hKE_bpf Q).not_ge hsub_le
  -- Compute `dim E = 1`.
  have hdimE : Divisor.dim E = 1 := by
    have hRR := Divisor.isRiemannRochDivisor_iff.mp hW E
    rw [hdegE, hWE_dim] at hRR
    omega
  -- Step A: `L((n + 1) • K - E) ≤ L(K) * L(n • K)` via the base-point-free pencil `1, z`.
  have hstepA : riemannRochSpace ((n + 1) • K - E) ≤
      riemannRochSpace K * riemannRochSpace (n • K) := by
    have heq_add : (n + 1) • K - E = n • K + Divisor.poles hF z := by
      rw [hpoles_eq, add_nsmul, one_nsmul]; abel
    have hsup_eq : riemannRochSpace (n • K + Divisor.poles hF z) =
        riemannRochSpace (n • K) ⊔ riemannRochSpace (n • K - Divisor.principal hF z) := by
      have hZ_eq : Divisor.zeros hF z = (K - E) + Divisor.principal hF z := by
        ext Q
        simp only [Divisor.coeff_zeros, WeilDivisor.coeff_add, Divisor.coeff_principal]
        have hpQ := congrArg (fun D : Divisor ℂ F ↦ D.coeff Q) hpoles_eq
        simp only [Divisor.coeff_poles] at hpQ
        omega
      have hdeg_AZ : Divisor.degree (n • K - Divisor.zeros hF z) =
          ((n : ℤ) - 1) * (2 * g - 2) + (g - 2) := by
        rw [Divisor.degree_sub, map_nsmul, nsmul_eq_mul, hK_deg, hZ_eq,
          Divisor.degree_add, Divisor.degree_principal hF z, add_zero,
          Divisor.degree_sub, hK_deg, hdegE]
        ring
      by_cases hn2 : 2 ≤ n
      · refine riemannRochSpace_add_poles_eq_sup hF hex z (n • K) ?_
        rw [hdeg_AZ]; nlinarith
      · have hn1 : n = 1 := by omega
        subst hn1
        simp only [one_nsmul]
        have hinf : K ⊓ (K - Divisor.principal hF z) = E - Divisor.principal hF z := by
          ext Q
          simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_sub, Divisor.coeff_principal]
          have hpQ := congrArg (fun D : Divisor ℂ F ↦ D.coeff Q) hpoles_eq
          simp only [Divisor.coeff_poles, WeilDivisor.coeff_sub] at hpQ
          omega
        have hsup : K ⊔ (K - Divisor.principal hF z) = K + Divisor.poles hF z := by
          ext Q
          simp only [WeilDivisor.coeff_sup, WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
            Divisor.coeff_principal, Divisor.coeff_poles]
          omega
        have hle :
            riemannRochSpace K ⊔ riemannRochSpace (K - Divisor.principal hF z) ≤
              riemannRochSpace (K + Divisor.poles hF z) := by
          rw [← hsup]
          exact sup_le (riemannRochSpace_mono le_sup_left) (riemannRochSpace_mono le_sup_right)
        have _ := finiteDimensional_riemannRochSpace hF K
        have _ := finiteDimensional_riemannRochSpace hF (K - Divisor.principal hF z)
        have _ := finiteDimensional_riemannRochSpace hF (K + Divisor.poles hF z)
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace K)
          (riemannRochSpace (K - Divisor.principal hF z))
        rw [← riemannRochSpace_inf, hinf] at hdim
        have hinf_dim : Module.finrank ℂ (riemannRochSpace (E - Divisor.principal hF z)) = 1 := by
          rw [← Divisor.dim_def, Divisor.dim_sub_principal, hdimE]
        have hK_dim' : Module.finrank ℂ (riemannRochSpace K) = g := by
          rw [← Divisor.dim_def, hK_dim]
        have hKz_dim : Module.finrank ℂ (riemannRochSpace (K - Divisor.principal hF z)) = g := by
          rw [← Divisor.dim_def, Divisor.dim_sub_principal, hK_dim]
        have hdeg_hi : Divisor.degree (K + Divisor.poles hF z) = 3 * g - 2 := by
          rw [Divisor.degree_add, hK_deg, hpoles_eq, Divisor.degree_sub, hK_deg, hdegE]
          omega
        have hdim_hi := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
          hF hex (D := K + Divisor.poles hF z) (by rw [hdeg_hi, ← hg_eq]; omega)
        rw [hdeg_hi, ← hg_eq] at hdim_hi
        rw [← Divisor.dim_def]
        omega
    intro f hf
    rw [heq_add, hsup_eq] at hf
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hf
    let b := (riemannRochSpaceEquivSubPrincipal hF z (n • K)).symm ⟨c, hc⟩
    have hc' : (z : F) * (b : F) = c := by
      rw [← riemannRochSpaceEquivSubPrincipal_apply]
      exact congrArg Subtype.val
        ((riemannRochSpaceEquivSubPrincipal hF z (n • K)).apply_symm_apply ⟨c, hc⟩)
    have hKE_le_K : K - E ≤ K := sub_le_self K hE_nonneg
    have h1_K : (1 : F) ∈ riemannRochSpace K := riemannRochSpace_mono hKE_le_K h1_KE
    have hz_K : (z : F) ∈ riemannRochSpace K := riemannRochSpace_mono hKE_le_K hz_KE
    rw [← hc']
    refine add_mem ?_ (Submodule.mul_mem_mul hz_K b.2)
    simpa only [one_mul] using Submodule.mul_mem_mul h1_K ha
  -- Step B: For each `P ∈ T`, pick `hP ∈ L(K - E + P) \ L(K - E) ⊆ L(K)`.
  have hex_hP : ∀ P ∈ T, ∃ h ∈ riemannRochSpace K, h ≠ 0 ∧
      P.ord h = -K.coeff P ∧
      ∀ Q ∈ T, Q ≠ P → -K.coeff Q + 1 ≤ Q.ord h := by
    intro P hPT
    have hEP_nonneg : 0 ≤ E - WeilDivisor.ofPoint P := by
      intro Q
      change 0 ≤ (E - WeilDivisor.ofPoint P).coeff Q
      rw [WeilDivisor.coeff_sub, hE_coeff Q]
      by_cases hQP : Q = P
      · subst hQP; simp [hPT, WeilDivisor.coeff_ofPoint_self]
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQP]; split_ifs <;> omega
    have hdim_EP : Divisor.dim (E - WeilDivisor.ofPoint P) = 1 := by
      have _ := finiteDimensional_riemannRochSpace hF E
      have _ := finiteDimensional_riemannRochSpace hF (E - WeilDivisor.ofPoint P)
      have h1 : 1 ≤ Divisor.dim (E - WeilDivisor.ofPoint P) := by
        have hle : riemannRochSpace (0 : Divisor ℂ F) ≤
            riemannRochSpace (E - WeilDivisor.ofPoint P) := riemannRochSpace_mono hEP_nonneg
        have hfin := Submodule.finrank_mono hle
        rw [← Divisor.dim_def, ← Divisor.dim_def,
          Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hfin
        exact hfin
      have h2 : Divisor.dim (E - WeilDivisor.ofPoint P) ≤ 1 := by
        have hle : riemannRochSpace (E - WeilDivisor.ofPoint P) ≤ riemannRochSpace E :=
          riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P))
        have hfin := Submodule.finrank_mono hle
        rw [← Divisor.dim_def, ← Divisor.dim_def, hdimE] at hfin
        exact hfin
      omega
    have hdeg_EP : Divisor.degree (E - WeilDivisor.ofPoint P) = (g : ℤ) - 3 := by
      rw [Divisor.degree_sub, hdegE, Divisor.degree_ofPoint,
        P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]; omega
    have hRR := Divisor.isRiemannRochDivisor_iff.mp hK (E - WeilDivisor.ofPoint P)
    rw [hdim_EP, hdeg_EP] at hRR
    have hsub_eq : K - (E - WeilDivisor.ofPoint P) = K - E + WeilDivisor.ofPoint P := by abel
    rw [hsub_eq] at hRR
    have hlt : riemannRochSpace (K - E) < riemannRochSpace (K - E + WeilDivisor.ofPoint P) := by
      have hle : riemannRochSpace (K - E) ≤ riemannRochSpace (K - E + WeilDivisor.ofPoint P) :=
        riemannRochSpace_mono (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hdim_eq : Divisor.dim (K - E) = Divisor.dim (K - E + WeilDivisor.ofPoint P) := by
        rw [Divisor.dim_def, Divisor.dim_def, heq]
      omega
    obtain ⟨h, hh_in, hh_notin⟩ := IsConcreteLE.exists_of_lt hlt
    have hh0 : h ≠ 0 := fun h0 ↦ hh_notin (h0 ▸ zero_mem _)
    have hh_K : h ∈ riemannRochSpace K :=
      riemannRochSpace_mono (by
        have : K - E + WeilDivisor.ofPoint P = K - (E - WeilDivisor.ofPoint P) := by abel
        rw [this]; exact sub_le_self K hEP_nonneg) hh_in
    have hEP1 : E.coeff P = 1 := by simp [hE_coeff, hPT]
    have hordP_ge : -K.coeff P ≤ P.ord h := by
      have h1 := (mem_riemannRochSpace_iff_neg_le_ord hh0).mp hh_in P
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hEP1,
        WeilDivisor.coeff_ofPoint_self] at h1
      omega
    have hordP_eq : P.ord h = -K.coeff P := by
      by_contra hne
      apply hh_notin
      rw [mem_riemannRochSpace_iff_neg_le_ord hh0]
      intro Q
      by_cases hQP : Q = P
      · subst hQP; rw [WeilDivisor.coeff_sub, hEP1]; omega
      · have h1 := (mem_riemannRochSpace_iff_neg_le_ord hh0).mp hh_in Q
        rwa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hQP, add_zero] at h1
    refine ⟨h, hh_K, hh0, hordP_eq, fun Q hQT hQP ↦ ?_⟩
    have hEQ1 : E.coeff Q = 1 := by simp [hE_coeff, hQT]
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hh0).mp hh_in Q
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, hEQ1,
      WeilDivisor.coeff_ofPoint_of_ne hQP, add_zero] at h1
    omega
  choose hP hhP_K hhP0 hhP_ordP hhP_ordQ using hex_hP
  -- Step C: Show `L((n + 1) • K) ≤ L(K) * L(n • K)` using `gP := hP^(n + 1)` (`P ∈ T`).
  have hK_mul : riemannRochSpace ((n + 1) • K) ≤
      riemannRochSpace K * riemannRochSpace (n • K) := by
    let gP : {P : Place ℂ F // P ∈ T} → F := fun P ↦ hP P.1 P.2 ^ (n + 1)
    let V : Submodule ℂ F := Submodule.span ℂ (Set.range gP)
    have hgP_in_mul : ∀ P : {P : Place ℂ F // P ∈ T},
        gP P ∈ riemannRochSpace K * riemannRochSpace (n • K) := fun P ↦ by
      change hP P.1 P.2 ^ (n + 1) ∈ _
      rw [pow_succ']
      refine Submodule.mul_mem_mul (hhP_K P.1 P.2) ?_
      exact riemannRochSpace_pow_le_riemannRochSpace_nsmul K n
        (Submodule.pow_mem_pow _ (hhP_K P.1 P.2) n)
    have hV_le_mul : V ≤ riemannRochSpace K * riemannRochSpace (n • K) := by
      rw [Submodule.span_le]; rintro _ ⟨P, rfl⟩; exact hgP_in_mul P
    have hV_le_n1K : V ≤ riemannRochSpace ((n + 1) • K) :=
      hV_le_mul.trans ((riemannRochSpace_mul_le_riemannRochSpace_add K (n • K)).trans
        (by rw [add_nsmul, one_nsmul, add_comm]))
    have hbase_le : riemannRochSpace ((n + 1) • K - E) ≤ riemannRochSpace ((n + 1) • K) :=
      riemannRochSpace_mono (sub_le_self _ hE_nonneg)
    have hM_le : riemannRochSpace ((n + 1) • K - E) ⊔ V ≤ riemannRochSpace ((n + 1) • K) :=
      sup_le hbase_le hV_le_n1K
    -- Independence mod `L((n + 1) • K - E)`: `∑ c_P gP ∈ L((n + 1) • K - E)` gives `c = 0`.
    have hmod_zero : ∀ c : {P : Place ℂ F // P ∈ T} → ℂ,
        ∑ P, c P • gP P ∈ riemannRochSpace ((n + 1) • K - E) → ∀ P, c P = 0 := by
      intro c hsum P
      by_contra hcP0
      let r : ℤ := -((n + 1 : ℤ) * K.coeff P.1 - 1)
      have hsum_filt : ∑ Q, c Q • gP Q ∈ P.1.filtration r := by
        rcases eq_or_ne (∑ Q, c Q • gP Q) 0 with h0 | h0
        · rw [h0]; exact zero_mem _
        · rw [P.1.mem_filtration_iff_le_ord h0]
          have h1 := (mem_riemannRochSpace_iff_neg_le_ord h0).mp hsum P.1
          have hEP1 : E.coeff P.1 = 1 := by simp [hE_coeff, P.2]
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hEP1] at h1
          simpa [r] using h1
      have hterm_filt : ∀ Q : {P : Place ℂ F // P ∈ T}, Q ≠ P →
          c Q • gP Q ∈ P.1.filtration r := fun Q hQP ↦ by
        rcases eq_or_ne (c Q • gP Q) 0 with h0 | h0
        · rw [h0]; exact zero_mem _
        · rw [P.1.mem_filtration_iff_le_ord h0]
          have hcQ0 : c Q ≠ 0 := fun h ↦ h0 (by simp [h])
          have hord_g : P.1.ord (gP Q) = ((n + 1 : ℕ) : ℤ) * P.1.ord (hP Q.1 Q.2) :=
            P.1.ord_pow (hP Q.1 Q.2) (n + 1)
          have halgQ0 : algebraMap ℂ F (c Q) ≠ 0 :=
            (map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hcQ0
          have hord_smul : P.1.ord (c Q • gP Q) = P.1.ord (gP Q) := by
            rw [Algebra.smul_def, P.1.ord_mul halgQ0 (pow_ne_zero _ (hhP0 Q.1 Q.2)),
              P.1.ord_algebraMap, zero_add]
          have hQ_bound := hhP_ordQ Q.1 Q.2 P.1 P.2 (fun heq ↦ hQP (Subtype.ext heq.symm))
          rw [hord_smul, hord_g]
          push_cast
          nlinarith
      have hrest_filt : ∑ Q ∈ Finset.univ.erase P, c Q • gP Q ∈ P.1.filtration r :=
        Submodule.sum_mem _ fun Q hQ ↦ hterm_filt Q (Finset.ne_of_mem_erase hQ)
      have hcPgP_eq : c P • gP P =
          (∑ Q, c Q • gP Q) - ∑ Q ∈ Finset.univ.erase P, c Q • gP Q := by
        rw [← Finset.add_sum_erase Finset.univ (fun Q ↦ c Q • gP Q) (Finset.mem_univ P)]
        abel
      have hcPgP_filt : c P • gP P ∈ P.1.filtration r :=
        hcPgP_eq ▸ sub_mem hsum_filt hrest_filt
      have halgP0 : algebraMap ℂ F (c P) ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℂ F) (algebraMap ℂ F).injective).mpr hcP0
      have hcPgP0 : c P • gP P ≠ 0 := by
        rw [Algebra.smul_def]
        exact mul_ne_zero halgP0 (pow_ne_zero _ (hhP0 P.1 P.2))
      have hord_ge := (P.1.mem_filtration_iff_le_ord hcPgP0).mp hcPgP_filt
      have hord_eq : P.1.ord (c P • gP P) = -((n + 1 : ℤ) * K.coeff P.1) := by
        rw [Algebra.smul_def, P.1.ord_mul halgP0 (pow_ne_zero _ (hhP0 P.1 P.2)),
          P.1.ord_algebraMap, zero_add, P.1.ord_pow (hP P.1 P.2) (n + 1), hhP_ordP P.1 P.2]
        push_cast; ring
      omega
    have hli_gP : LinearIndependent ℂ gP := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact hmod_zero c (hc ▸ zero_mem _)
    have hdisj : riemannRochSpace ((n + 1) • K - E) ⊓ V = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxL, hxV⟩
      change x ∈ Submodule.span ℂ (Set.range gP) at hxV
      rw [Submodule.mem_span_range_iff_exists_fun] at hxV
      obtain ⟨c, rfl⟩ := hxV
      have hc0 := hmod_zero c hxL
      simp [hc0]
    have hdimV : Module.finrank ℂ V = g - 2 := by
      rw [finrank_span_eq_card hli_gP, Fintype.card_coe, hTcard]
    have _ := finiteDimensional_riemannRochSpace hF ((n + 1) • K - E)
    have _ := finiteDimensional_riemannRochSpace hF ((n + 1) • K)
    have _ : FiniteDimensional ℂ V := Module.Finite.of_injective (Submodule.inclusion hV_le_n1K)
      (Submodule.inclusion_injective hV_le_n1K)
    have hdeg_base : Divisor.degree ((n + 1) • K - E) =
        ((n : ℤ) + 1) * (2 * g - 2) - (g - 2) := by
      rw [Divisor.degree_sub, map_nsmul, nsmul_eq_mul, hK_deg, hdegE]; push_cast; ring
    have hdeg_top : Divisor.degree ((n + 1) • K) = ((n : ℤ) + 1) * (2 * g - 2) := by
      rw [map_nsmul, nsmul_eq_mul, hK_deg]; push_cast; ring
    have hn_pos : (1 : ℤ) ≤ n := by omega
    have hg_z : (3 : ℤ) ≤ g := by omega
    have hdim_base := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := (n + 1) • K - E) (by rw [hdeg_base, ← hg_eq]; nlinarith)
    have hdim_top := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex (D := (n + 1) • K) (by rw [hdeg_top, ← hg_eq]; nlinarith)
    rw [hdeg_base, ← hg_eq] at hdim_base
    rw [hdeg_top, ← hg_eq] at hdim_top
    have hM_eq : riemannRochSpace ((n + 1) • K - E) ⊔ V = riemannRochSpace ((n + 1) • K) := by
      refine Submodule.eq_of_le_of_finrank_eq hM_le ?_
      have h := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace ((n + 1) • K - E)) V
      rw [hdisj, finrank_bot, add_zero, hdimV, ← Divisor.dim_def] at h
      rw [h, ← Divisor.dim_def]
      omega
    rw [← hM_eq]
    exact sup_le hstepA hV_le_mul
  -- Step D: Transfer `L((n + 1) • K) ≤ L(K) * L(n • K)` back from `K = W + div(u₁)` to `W`.
  have hprinc_pow :
      ∀ k : ℕ, Divisor.principal hF (u₁ ^ k) = k • Divisor.principal hF u₁ := by
    intro k; ext P
    rw [Divisor.coeff_principal, WeilDivisor.coeff_nsmul, Divisor.coeff_principal,
      Units.val_pow_eq_pow_val, P.ord_pow]
  intro f hf
  have hpow_div : (n + 1) • K = (n + 1) • W + Divisor.principal hF (u₁ ^ (n + 1)) := by
    dsimp only [K]; rw [nsmul_add, hprinc_pow]
  have hfK : ((u₁⁻¹ ^ (n + 1) : Fˣ) : F) * f ∈ riemannRochSpace ((n + 1) • K) := by
    have h := mul_mem_riemannRochSpace_sub_principal hF (u₁⁻¹ ^ (n + 1)) hf
    rw [inv_pow, Divisor.principal_inv, sub_neg_eq_add, ← hpow_div] at h
    exact h
  have hmulK : ((u₁⁻¹ ^ (n + 1) : Fˣ) : F) * f ∈
      riemannRochSpace K * riemannRochSpace (n • K) := hK_mul hfK
  have hshift : ∀ y ∈ riemannRochSpace K * riemannRochSpace (n • K),
      ((u₁ ^ (n + 1) : Fˣ) : F) * y ∈ riemannRochSpace W * riemannRochSpace (n • W) := by
    intro y hy
    refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
    · have haW : (u₁ : F) * a ∈ riemannRochSpace W := by
        have h := mul_mem_riemannRochSpace_sub_principal hF u₁ ha
        rwa [show K - Divisor.principal hF u₁ = W by dsimp only [K]; abel] at h
      have hbW : ((u₁ ^ n : Fˣ) : F) * b ∈ riemannRochSpace (n • W) := by
        have h := mul_mem_riemannRochSpace_sub_principal hF (u₁ ^ n) hb
        have hsub : n • K - Divisor.principal hF (u₁ ^ n) = n • W := by
          dsimp only [K]; rw [nsmul_add, hprinc_pow]; abel
        rwa [hsub] at h
      have hfac : ((u₁ ^ (n + 1) : Fˣ) : F) * (a * b) =
          ((u₁ : F) * a) * (((u₁ ^ n : Fˣ) : F) * b) := by
        push_cast; rw [pow_succ']; ring
      rw [hfac]
      exact Submodule.mul_mem_mul haW hbW
    · rw [mul_add]; exact add_mem h₁ h₂
  have hres := hshift _ hmulK
  have hid : ((u₁ ^ (n + 1) : Fˣ) : F) * (((u₁⁻¹ ^ (n + 1) : Fˣ) : F) * f) = f := by
    push_cast
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ u₁.ne_zero, one_pow, one_mul]
  rwa [hid] at hres

/-- **Max Noether's theorem in power form**: for every `n : ℕ`, `L(n W) ≤ L(W) ^ n`. -/
theorem k3_max_noether_pow (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 3 ≤ g)
    (hnh : ¬ IsHyperellipticFunctionField ℂ F) (n : ℕ) :
    riemannRochSpace (n • W) ≤ riemannRochSpace W ^ n := by
  have hex : IsIntegrallyClosedIn ℂ F := complex_isIntegrallyClosedIn
  exact (Divisor.adjoin_sectionRingGrade_one_eq_top_iff.mp
    (Divisor.adjoin_sectionRingGrade_one_eq_top hF hex
      (fun k hk ↦ k3_max_noether_mul hF hW hg hnh k hk))) n

/-- **Max Noether's theorem for section rings**: the canonical section ring `R(F, W)` of a
non-hyperelliptic complex function field of genus `g ≥ 3` is generated in degree `1`. -/
theorem k3_max_noether_sectionRing (hF : IsFunctionField ℂ F) {W : Divisor ℂ F} {g : ℕ}
    (hW : W.IsRiemannRochDivisor g) (hg : 3 ≤ g)
    (hnh : ¬ IsHyperellipticFunctionField ℂ F) :
    Algebra.adjoin ℂ (Divisor.sectionRingGrade W 1 : Set (Divisor.sectionRing W)) = ⊤ :=
  Divisor.adjoin_sectionRingGrade_one_eq_top hF complex_isIntegrallyClosedIn
    (fun k hk ↦ k3_max_noether_mul hF hW hg hnh k hk)

end

end AlgebraicGeometry.K3Projective
