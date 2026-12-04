module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CollarParametrix

/-!
# Global Parabolic Neumann Parametrix and Defect Contraction

Assembles the interior and boundary collar parametrix pieces from `ParametrixPieces` and
`CollarParametrix`, proves the exact global parabolic PDE
`∂_t P_tm + λ P_tm - Δ_w P_sp = curryCylOpenL (f + parametrixDefect f)`,
and proves that `‖parametrixDefect‖ ≤ 1 / 2` once the collar metric oscillation `ε ≤ ε₀`
and the spectral shift `λ ≥ λ₀` are chosen appropriately.
-/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open PaperLib.PDE
open scoped ContDiff ENNReal RealInnerProductSpace Distributions

namespace TauCeti.PDE

public section

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

section GlobalParametrix

private lemma sum_main_eq_self {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (∑ i : Fin A.nInt, intPieceEtaCylL A T p i (intPieceRHSL A T p i f)) +
        ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f = f := by
  refine Lp.ext ?_
  have hint_all : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T, ∀ i ∈ (Finset.univ : Finset (Fin A.nInt)),
      (intPieceEtaCylL A T p i (intPieceRHSL A T p i f) : Euc N × ℝ → ℝ) z =
        A.χInt i z.1 * f z :=
    (ae_ball_iff Finset.univ.countable_toSet).2 fun i _ => coeFn_intPieceMain A T p i f
  have hbdy_all : ∀ᵐ z ∂parabolicCylinderMeasure Ω.1 T, ∀ j ∈ (Finset.univ : Finset (Fin A.nBdy)),
      ((∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f :
        Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) : Euc N × ℝ → ℝ) z = A.χBdy j z.1 * f z :=
    (ae_ball_iff Finset.univ.countable_toSet).2 fun j _ => coeFn_bdyChartMain cfg T p j f
  filter_upwards [Lp.coeFn_add (∑ i : Fin A.nInt, intPieceEtaCylL A T p i (intPieceRHSL A T p i f))
      (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f),
    coeFn_finset_sum_lp Finset.univ (fun i : Fin A.nInt =>
      intPieceEtaCylL A T p i (intPieceRHSL A T p i f)),
    coeFn_finset_sum_lp Finset.univ (fun j : Fin A.nBdy =>
      ∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f),
    hint_all, hbdy_all, ae_mem_cyl_fst Ω T] with z hadd hs1 hs2 hi hj hzΩ
  rw [hadd, Pi.add_apply, hs1, hs2]
  have h1 : ∑ i : Fin A.nInt,
        (intPieceEtaCylL A T p i (intPieceRHSL A T p i f) : Euc N × ℝ → ℝ) z =
      ∑ i : Fin A.nInt, A.χInt i z.1 * f z :=
    Finset.sum_congr rfl fun i _ => hi i (Finset.mem_univ i)
  have h2 : ∑ j : Fin A.nBdy,
        ((∑ m ∈ (cfg.S j).attach, bdyPieceMainCyl cfg T p j m.2 f :
          Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) : Euc N × ℝ → ℝ) z =
      ∑ j : Fin A.nBdy, A.χBdy j z.1 * f z :=
    Finset.sum_congr rfl fun j _ => hj j (Finset.mem_univ j)
  rw [h1, h2, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, A.hsum_one z.1 (subset_closure hzΩ),
    one_mul]

private def pieceSumCLM {ι₁ ι₂ α E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t : ι₂ → Finset α)
    (L₁ : ι₁ → E →L[ℝ] F) (L₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F) : E →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun x => (∑ i ∈ s₁, L₁ i x) + ∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x
      map_add' := fun x y => by
        simp only [map_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_add] }
    ((∑ i ∈ s₁, ‖L₁ i‖) + ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖)
    fun x => by
      have h1 : ‖∑ i ∈ s₁, L₁ i x‖ ≤ (∑ i ∈ s₁, ‖L₁ i‖) * ‖x‖ := by
        calc ‖∑ i ∈ s₁, L₁ i x‖ ≤ ∑ i ∈ s₁, ‖L₁ i x‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ s₁, ‖L₁ i‖ * ‖x‖ := Finset.sum_le_sum fun i _ => le_opNorm (L₁ i) x
          _ = (∑ i ∈ s₁, ‖L₁ i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      have h2 : ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x‖ ≤
          (∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖) * ‖x‖ := by
        calc ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x‖
            ≤ ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m x‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
          _ ≤ ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖ * ‖x‖ :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => le_opNorm (L₂ j m) x
          _ = (∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖) * ‖x‖ := by
              simp_rw [← Finset.sum_mul]
      calc ‖(∑ i ∈ s₁, L₁ i x) + ∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x‖
          ≤ ‖∑ i ∈ s₁, L₁ i x‖ + ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x‖ := norm_add_le _ _
        _ ≤ (∑ i ∈ s₁, ‖L₁ i‖) * ‖x‖ +
              (∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖) * ‖x‖ := add_le_add h1 h2
        _ = ((∑ i ∈ s₁, ‖L₁ i‖) + ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖L₂ j m‖) * ‖x‖ :=
            (add_mul _ _ _).symm

/-- Global parabolic Neumann parametrix cylinder component `P_cyl : L^p(Q_T) →L L^p(Q_T)`. -/
def parametrixCyl {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  pieceSumCLM Finset.univ Finset.univ cfg.S
    (fun i : Fin A.nInt => intPieceCyl A T lam p hpt i)
    (fun (j : Fin A.nBdy) m => bdyPieceCyl cfg T lam p hpt j m.2)

/-- Global parabolic Neumann parametrix time-derivative cylinder component `P_dt`. -/
def parametrixDt {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure Ω.1 T) :=
  pieceSumCLM Finset.univ Finset.univ cfg.S
    (fun i : Fin A.nInt => intPieceDt A T lam hlam p hpt i)
    (fun (j : Fin A.nBdy) m => bdyPieceDt cfg T lam hlam p hpt j m.2)

/-- Global parabolic Neumann parametrix Bochner-`W^{1,p}` time trajectory `P_tm`. -/
def parametrixTm {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      BochnerW1p T p (Lp ℝ p (volume.restrict Ω.1)) :=
  pieceSumCLM Finset.univ Finset.univ cfg.S
    (fun i : Fin A.nInt => intPieceTm A T lam hlam p hpt i)
    (fun (j : Fin A.nBdy) m => bdyPieceTm cfg T lam hlam p hpt j m.2)

/-- Global parabolic Neumann parametrix spatial `L^p(0, T; W^{2,p}(Ω))` trajectory `P_sp`. -/
def parametrixSp {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  pieceSumCLM Finset.univ Finset.univ cfg.S
    (fun i : Fin A.nInt => intPieceSp A T lam hlam p hpt i)
    (fun (j : Fin A.nBdy) m => bdyPieceSp cfg T lam hlam p hpt j m.2)

/-- Global curried commutator defect of the parabolic Neumann parametrix. -/
def parametrixErrCurried {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure Ω.1 T) →L[ℝ]
      Lp (Lp ℝ p (volume.restrict Ω.1)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
  pieceSumCLM Finset.univ Finset.univ cfg.S
    (fun i : Fin A.nInt => intPieceErrCurried A T lam hlam p hpt i)
    (fun (j : Fin A.nBdy) m => bdyPieceErrCurried cfg T lam hlam p hpt j m.2)

/-- Global cylinder defect operator `K : L^p(Q_T) →L L^p(Q_T)` satisfying
`(∂_t + λ - Δ_w) P = 1 + K`. -/
def parametrixDefect {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T) :=
  -((uncurryCylOpenL Ω T p hpt).comp (parametrixErrCurried cfg T lam hlam p hpt))

@[simp]
theorem parametrixDefect_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) :
    parametrixDefect cfg T lam hlam p hpt f =
      -uncurryCylOpenL Ω T p hpt (parametrixErrCurried cfg T lam hlam p hpt f) := by
  dsimp only [parametrixDefect]; rfl

private lemma sum_pde_split {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) (d₁ d₂ v₁ v₂ l₁ l₂ e₁ e₂ : E) :
    (d₁ + d₂) + lam • (v₁ + v₂) - (l₁ + l₂) + (e₁ + e₂) =
      (d₁ + lam • v₁ - l₁ + e₁) + (d₂ + lam • v₂ - l₂ + e₂) := by
  rw [smul_add]; abel

private lemma finset_sum_pde_split {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (lam : ℝ) (d v l e : ι → E) :
    (∑ i ∈ s, d i) + lam • (∑ i ∈ s, v i) - (∑ i ∈ s, l i) + (∑ i ∈ s, e i) =
      ∑ i ∈ s, (d i + lam • v i - l i + e i) := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

private lemma pieceSumCLM_comp_eq {ι₁ ι₂ α E F₁ F₂ H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t : ι₂ → Finset α)
    (G₁ : F₁ →L[ℝ] H) (G₂ : F₂ →L[ℝ] H)
    (L₁ : ι₁ → E →L[ℝ] F₁) (L₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F₁)
    (M₁ : ι₁ → E →L[ℝ] F₂) (M₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F₂)
    (x : E)
    (h1 : ∀ i ∈ s₁, G₁ (L₁ i x) = G₂ (M₁ i x))
    (h2 : ∀ j ∈ s₂, ∀ m ∈ (t j).attach, G₁ (L₂ j m x) = G₂ (M₂ j m x)) :
    G₁ (pieceSumCLM s₁ s₂ t L₁ L₂ x) = G₂ (pieceSumCLM s₁ s₂ t M₁ M₂ x) := by
  dsimp only [pieceSumCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_sum, map_sum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl h1) (Finset.sum_congr rfl fun j hj => ?_)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun m hm => h2 j hj m hm

private lemma pieceSumCLM_map_eq_zero {ι₁ ι₂ α E F H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t : ι₂ → Finset α)
    (G : F →L[ℝ] H)
    (L₁ : ι₁ → E →L[ℝ] F) (L₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F)
    (x : E)
    (h1 : ∀ i ∈ s₁, G (L₁ i x) = 0)
    (h2 : ∀ j ∈ s₂, ∀ m ∈ (t j).attach, G (L₂ j m x) = 0) :
    G (pieceSumCLM s₁ s₂ t L₁ L₂ x) = 0 := by
  dsimp only [pieceSumCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_sum, map_sum, Finset.sum_eq_zero h1,
    Finset.sum_eq_zero fun j hj => by rw [map_sum]; exact Finset.sum_eq_zero (h2 j hj), add_zero]

private lemma pieceSumCLM_pde_eq {ι₁ ι₂ α E F₁ F₂ H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t : ι₂ → Finset α)
    (lam : ℝ) (D V : F₁ →L[ℝ] H) (L : F₂ →L[ℝ] H) (C : E →L[ℝ] H)
    (Tm₁ : ι₁ → E →L[ℝ] F₁) (Tm₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F₁)
    (Sp₁ : ι₁ → E →L[ℝ] F₂) (Sp₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] F₂)
    (Err₁ : ι₁ → E →L[ℝ] H) (Err₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] H)
    (R₁ : ι₁ → E) (R₂ : ∀ j, {k // k ∈ t j} → E) (x : E)
    (h1 : ∀ i ∈ s₁, D (Tm₁ i x) + lam • V (Tm₁ i x) - L (Sp₁ i x) + Err₁ i x = C (R₁ i))
    (h2 : ∀ j ∈ s₂, ∀ m ∈ (t j).attach,
      D (Tm₂ j m x) + lam • V (Tm₂ j m x) - L (Sp₂ j m x) + Err₂ j m x = C (R₂ j m))
    (hsum : (∑ i ∈ s₁, R₁ i) + ∑ j ∈ s₂, ∑ m ∈ (t j).attach, R₂ j m = x) :
    D (pieceSumCLM s₁ s₂ t Tm₁ Tm₂ x) + lam • V (pieceSumCLM s₁ s₂ t Tm₁ Tm₂ x) -
        L (pieceSumCLM s₁ s₂ t Sp₁ Sp₂ x) =
      C x - pieceSumCLM s₁ s₂ t Err₁ Err₂ x := by
  refine eq_sub_of_add_eq ?_
  dsimp only [pieceSumCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_add, map_add, sum_pde_split, map_sum, map_sum, map_sum, map_sum, map_sum,
    map_sum, finset_sum_pde_split, finset_sum_pde_split]
  have hA : ∑ i ∈ s₁, (D (Tm₁ i x) + lam • V (Tm₁ i x) - L (Sp₁ i x) + Err₁ i x) =
      C (∑ i ∈ s₁, R₁ i) := by
    rw [map_sum]; exact Finset.sum_congr rfl h1
  have hB : ∑ j ∈ s₂,
        (D (∑ m ∈ (t j).attach, Tm₂ j m x) + lam • V (∑ m ∈ (t j).attach, Tm₂ j m x) -
          L (∑ m ∈ (t j).attach, Sp₂ j m x) + ∑ m ∈ (t j).attach, Err₂ j m x) =
      C (∑ j ∈ s₂, ∑ m ∈ (t j).attach, R₂ j m) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_sum, map_sum, map_sum, map_sum, finset_sum_pde_split]
    exact Finset.sum_congr rfl fun m hm => h2 j hj m hm
  rw [hA, hB, ← map_add, hsum]

private lemma norm_pieceSumCLM_split_le {ι₁ ι₂ α E H : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (t : ι₂ → Finset α)
    (L₁ : ι₁ → E →L[ℝ] H)
    (L₂ P₂ Q₂ : ∀ j, {k // k ∈ t j} → E →L[ℝ] H)
    (hsplit : ∀ j ∈ s₂, ∀ m ∈ (t j).attach, L₂ j m = P₂ j m + Q₂ j m) (x : E) :
    ‖pieceSumCLM s₁ s₂ t L₁ L₂ x‖ ≤
      (∑ i ∈ s₁, ‖L₁ i x‖) +
        (∑ j ∈ s₂, ‖∑ m ∈ (t j).attach, P₂ j m x‖) +
        ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖Q₂ j m x‖ := by
  dsimp only [pieceSumCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hbdy : ∑ j ∈ s₂, ∑ m ∈ (t j).attach, L₂ j m x =
      (∑ j ∈ s₂, ∑ m ∈ (t j).attach, P₂ j m x) +
        ∑ j ∈ s₂, ∑ m ∈ (t j).attach, Q₂ j m x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => by rw [hsplit j hj m hm, add_apply]
  rw [hbdy]
  have h1 : ‖∑ i ∈ s₁, L₁ i x‖ ≤ ∑ i ∈ s₁, ‖L₁ i x‖ := norm_sum_le _ _
  have h2 : ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, P₂ j m x‖ ≤
      ∑ j ∈ s₂, ‖∑ m ∈ (t j).attach, P₂ j m x‖ := norm_sum_le _ _
  have h3 : ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, Q₂ j m x‖ ≤
      ∑ j ∈ s₂, ∑ m ∈ (t j).attach, ‖Q₂ j m x‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
  have htri : ‖(∑ i ∈ s₁, L₁ i x) +
        ((∑ j ∈ s₂, ∑ m ∈ (t j).attach, P₂ j m x) +
          ∑ j ∈ s₂, ∑ m ∈ (t j).attach, Q₂ j m x)‖ ≤
      ‖∑ i ∈ s₁, L₁ i x‖ +
        (‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, P₂ j m x‖ +
          ‖∑ j ∈ s₂, ∑ m ∈ (t j).attach, Q₂ j m x‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  linarith

private lemma parametrixSp_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    parametrixSp cfg T lam hlam p hpt f =
      (∑ i : Fin A.nInt, intPieceSp A T lam hlam p hpt i f) +
        ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, bdyPieceSp cfg T lam hlam p hpt j m.2 f := by
  dsimp only [parametrixSp, pieceSumCLM]; rfl

theorem bochnerW1pValue_parametrixTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pValue (parametrixTm cfg T lam hlam p hpt.ne f) =
      curryCylOpenL Ω T p (parametrixCyl cfg T lam p hpt.ne f) :=
  (bochnerW1pValueL_apply (parametrixTm cfg T lam hlam p hpt.ne f)).symm.trans
    (pieceSumCLM_comp_eq Finset.univ Finset.univ cfg.S
      (bochnerW1pValueL T p (Lp ℝ p (volume.restrict Ω.1))) (curryCylOpenL Ω T p)
      (fun i : Fin A.nInt => intPieceTm A T lam hlam p hpt.ne i)
      (fun (j : Fin A.nBdy) m => bdyPieceTm cfg T lam hlam p hpt.ne j m.2)
      (fun i : Fin A.nInt => intPieceCyl A T lam p hpt.ne i)
      (fun (j : Fin A.nBdy) m => bdyPieceCyl cfg T lam p hpt.ne j m.2) f
      (fun i _ => (bochnerW1pValueL_apply _).trans (bochnerW1pValue_intPieceTm A hlam hp1 hpt i f))
      (fun j _ m _ => (bochnerW1pValueL_apply _).trans
        (bochnerW1pValue_bdyPieceTm cfg hlam hp1 hpt j m.2 f)))

theorem bochnerW1pDeriv_parametrixTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (parametrixTm cfg T lam hlam p hpt.ne f) =
      curryCylOpenL Ω T p (parametrixDt cfg T lam hlam p hpt.ne f) :=
  (bochnerW1pDerivL_apply (parametrixTm cfg T lam hlam p hpt.ne f)).symm.trans
    (pieceSumCLM_comp_eq Finset.univ Finset.univ cfg.S
      (bochnerW1pDerivL T p (Lp ℝ p (volume.restrict Ω.1))) (curryCylOpenL Ω T p)
      (fun i : Fin A.nInt => intPieceTm A T lam hlam p hpt.ne i)
      (fun (j : Fin A.nBdy) m => bdyPieceTm cfg T lam hlam p hpt.ne j m.2)
      (fun i : Fin A.nInt => intPieceDt A T lam hlam p hpt.ne i)
      (fun (j : Fin A.nBdy) m => bdyPieceDt cfg T lam hlam p hpt.ne j m.2) f
      (fun i _ => (bochnerW1pDerivL_apply _).trans (bochnerW1pDeriv_intPieceTm A hlam hp1 hpt i f))
      (fun j _ m _ => (bochnerW1pDerivL_apply _).trans
        (bochnerW1pDeriv_bdyPieceTm cfg hlam hp1 hpt j m.2 f)))

theorem valueL_compLpL_parametrixSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    (wkp2ValL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (parametrixSp cfg T lam hlam p hpt.ne f) =
      curryCylOpenL Ω T p (parametrixCyl cfg T lam p hpt.ne f) :=
  pieceSumCLM_comp_eq Finset.univ Finset.univ cfg.S
    ((wkp2ValL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))) (curryCylOpenL Ω T p)
    (fun i : Fin A.nInt => intPieceSp A T lam hlam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceSp cfg T lam hlam p hpt.ne j m.2)
    (fun i : Fin A.nInt => intPieceCyl A T lam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceCyl cfg T lam p hpt.ne j m.2) f
    (fun i _ => valueL_compLpL_intPieceSp A hlam hp1 hpt i f)
    (fun j _ m _ => valueL_compLpL_bdyPieceSp cfg hlam hp1 hpt j m.2 f)

theorem bochnerW1pHasTraceZero_parametrixTm {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hpt : p < ⊤) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pHasTraceZero (parametrixTm cfg T lam hlam p hpt.ne f) 0 := by
  rw [← bochnerW1pTraceZeroL_eq_iff hT]
  exact pieceSumCLM_map_eq_zero Finset.univ Finset.univ cfg.S
    (bochnerW1pTraceZeroL T hT p (Lp ℝ p (volume.restrict Ω.1)))
    (fun i : Fin A.nInt => intPieceTm A T lam hlam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceTm cfg T lam hlam p hpt.ne j m.2) f
    (fun i _ => (bochnerW1pTraceZeroL_eq_iff hT).2
      (bochnerW1pHasTraceZero_intPieceTm A hT hlam hp1 hpt i f))
    (fun j _ m _ => (bochnerW1pTraceZeroL_eq_iff hT).2
      (bochnerW1pHasTraceZero_bdyPieceTm cfg hT hlam hp1 hpt j m.2 f))

theorem isNeumannCompatibleW2p_parametrixSp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω.1)
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      IsNeumannCompatibleW2p Ω p (parametrixSp cfg T lam hlam p hpt.ne f t) := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hsp := parametrixSp_apply cfg T lam hlam p hpt.ne f
  refine Eq.subst (motive := fun U : Lp (TauCeti.Wkp volume Ω p 2) p ν =>
      ∀ᵐ t ∂ν, IsNeumannCompatibleW2p Ω p (U t)) hsp.symm ?_
  have hint_all : ∀ᵐ t ∂ν, ∀ i ∈ (Finset.univ : Finset (Fin A.nInt)),
      IsNeumannCompatibleW2p Ω p (intPieceSp A T lam hlam p hpt.ne i f t) :=
    (ae_ball_iff Finset.univ.countable_toSet).2 fun i _ =>
      isNeumannCompatibleW2p_intPieceSp hΩ A hlam hpt.ne i f
  have hbdy_all : ∀ᵐ t ∂ν, ∀ j ∈ (Finset.univ : Finset (Fin A.nBdy)),
      IsNeumannCompatibleW2p Ω p
        ((∑ m ∈ (cfg.S j).attach, bdyPieceSp cfg T lam hlam p hpt.ne j m.2 f :
          Lp (TauCeti.Wkp volume Ω p 2) p ν) t) := by
    refine (ae_ball_iff Finset.univ.countable_toSet).2 fun j _ => ?_
    have hmj : ∀ᵐ t ∂ν, ∀ m ∈ (cfg.S j).attach,
        IsNeumannCompatibleW2p Ω p (bdyPieceSp cfg T lam hlam p hpt.ne j m.2 f t) :=
      (ae_ball_iff (cfg.S j).attach.countable_toSet).2 fun m _ =>
        isNeumannCompatibleW2p_bdyPieceSp hΩ cfg hlam hp1 hpt j m.2 f
    filter_upwards [coeFn_finset_sum_lp (cfg.S j).attach
        (fun m => bdyPieceSp cfg T lam hlam p hpt.ne j m.2 f), hmj] with t hsum hm
    refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) hsum.symm ?_
    exact isNeumannCompatibleW2p_sum hΩ (cfg.S j).attach _ hm
  filter_upwards [Lp.coeFn_add (∑ i : Fin A.nInt, intPieceSp A T lam hlam p hpt.ne i f)
      (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, bdyPieceSp cfg T lam hlam p hpt.ne j m.2 f),
    coeFn_finset_sum_lp Finset.univ (fun i : Fin A.nInt => intPieceSp A T lam hlam p hpt.ne i f),
    coeFn_finset_sum_lp Finset.univ (fun j : Fin A.nBdy =>
      ∑ m ∈ (cfg.S j).attach, bdyPieceSp cfg T lam hlam p hpt.ne j m.2 f),
    hint_all, hbdy_all] with t hadd hs1 hs2 hi hj
  refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) hadd.symm ?_
  refine isNeumannCompatibleW2p_add ?_ ?_
  · refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) hs1.symm ?_
    exact isNeumannCompatibleW2p_sum hΩ Finset.univ _ hi
  · refine Eq.subst (motive := fun w => IsNeumannCompatibleW2p Ω p w) hs2.symm ?_
    exact isNeumannCompatibleW2p_sum hΩ Finset.univ _ hj

theorem parametrix_pde {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : NeumannAtlas hN Ω} {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)) :
    bochnerW1pDeriv (parametrixTm cfg T lam hlam p hpt.ne f) +
        lam • bochnerW1pValue (parametrixTm cfg T lam hlam p hpt.ne f) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (parametrixSp cfg T lam hlam p hpt.ne f) =
      curryCylOpenL Ω T p (f + parametrixDefect cfg T lam hlam p hpt.ne f) := by
  have hrhs : curryCylOpenL Ω T p (f + parametrixDefect cfg T lam hlam p hpt.ne f) =
      curryCylOpenL Ω T p f - parametrixErrCurried cfg T lam hlam p hpt.ne f := by
    calc curryCylOpenL Ω T p (f + parametrixDefect cfg T lam hlam p hpt.ne f)
        = curryCylOpenL Ω T p f +
            curryCylOpenL Ω T p (parametrixDefect cfg T lam hlam p hpt.ne f) := map_add _ _ _
      _ = curryCylOpenL Ω T p f +
            curryCylOpenL Ω T p (-uncurryCylOpenL Ω T p hpt.ne
              (parametrixErrCurried cfg T lam hlam p hpt.ne f)) :=
          congrArg (fun g => curryCylOpenL Ω T p f + curryCylOpenL Ω T p g)
            (parametrixDefect_apply cfg T lam hlam p hpt.ne f)
      _ = curryCylOpenL Ω T p f +
            -curryCylOpenL Ω T p (uncurryCylOpenL Ω T p hpt.ne
              (parametrixErrCurried cfg T lam hlam p hpt.ne f)) :=
          congrArg (curryCylOpenL Ω T p f + ·) (map_neg (curryCylOpenL Ω T p) _)
      _ = curryCylOpenL Ω T p f - parametrixErrCurried cfg T lam hlam p hpt.ne f :=
          (congrArg (fun e => curryCylOpenL Ω T p f + -e)
            (curryCylOpenL_uncurryCylOpenL Ω T p hpt.ne _)).trans (sub_eq_add_neg _ _).symm
  have hlhs : bochnerW1pDeriv (parametrixTm cfg T lam hlam p hpt.ne f) +
        lam • bochnerW1pValue (parametrixTm cfg T lam hlam p hpt.ne f) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (parametrixSp cfg T lam hlam p hpt.ne f) =
      bochnerW1pDerivL T p (Lp ℝ p (volume.restrict Ω.1)) (parametrixTm cfg T lam hlam p hpt.ne f) +
        lam • bochnerW1pValueL T p (Lp ℝ p (volume.restrict Ω.1))
          (parametrixTm cfg T lam hlam p hpt.ne f) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (parametrixSp cfg T lam hlam p hpt.ne f) :=
    congrArg (· - _) (congrArg₂ (· + lam • ·)
      (bochnerW1pDerivL_apply _).symm (bochnerW1pValueL_apply _).symm)
  refine hlhs.trans ((pieceSumCLM_pde_eq Finset.univ Finset.univ cfg.S lam
    (bochnerW1pDerivL T p (Lp ℝ p (volume.restrict Ω.1)))
    (bochnerW1pValueL T p (Lp ℝ p (volume.restrict Ω.1)))
    ((wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
    (curryCylOpenL Ω T p)
    (fun i : Fin A.nInt => intPieceTm A T lam hlam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceTm cfg T lam hlam p hpt.ne j m.2)
    (fun i : Fin A.nInt => intPieceSp A T lam hlam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceSp cfg T lam hlam p hpt.ne j m.2)
    (fun i : Fin A.nInt => intPieceErrCurried A T lam hlam p hpt.ne i)
    (fun (j : Fin A.nBdy) m => bdyPieceErrCurried cfg T lam hlam p hpt.ne j m.2)
    (fun i : Fin A.nInt => intPieceEtaCylL A T p i (intPieceRHSL A T p i f))
    (fun (j : Fin A.nBdy) m => bdyPieceMainCyl cfg T p j m.2 f) f
    (fun i _ =>
      (congrArg (· + _) (congrArg (· - _) (congrArg₂ (· + lam • ·)
        (bochnerW1pDerivL_apply _) (bochnerW1pValueL_apply _)))).trans
        (intPiece_pde A hlam hp1 hpt i f))
    (fun j _ m _ =>
      (congrArg (· + _) (congrArg (· - _) (congrArg₂ (· + lam • ·)
        (bochnerW1pDerivL_apply _) (bochnerW1pValueL_apply _)))).trans
        (bdyPiece_pde cfg hlam hp1 hpt j m.2 f))
    (sum_main_eq_self cfg T p f)).trans hrhs.symm)

theorem exists_opNorm_parametrixDefect_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (A : NeumannAtlas hN Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {δ ε : ℝ} (cfg : CollarGridConfig A δ ε), ε ≤ ε₀ →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ {T lam : ℝ} (hlam : 0 < lam), lam₀ ≤ lam →
        ‖parametrixDefect cfg T lam hlam p hpt.ne‖ ≤ 1 / 2 := by
  have hprin_j : ∀ j : Fin A.nBdy, ∃ C : ℝ, 0 < C ∧ ∀ {δ ε : ℝ} (cfg : CollarGridConfig A δ ε)
      {T lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
      ‖∑ m ∈ (cfg.S j).attach, bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤
        C * ε * ‖f‖ :=
    fun j => exists_uniform_bdyPrin_const A hp1 hpt j
  choose Cprin hCprin0 hCprin using hprin_j
  let Cprin_tot : ℝ := (∑ j : Fin A.nBdy, Cprin j) + 1
  have hCprin_tot_pos : 0 < Cprin_tot :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hCprin0 j).le) zero_lt_one
  refine ⟨1 / (4 * Cprin_tot), by positivity, fun {δ ε} cfg hε => ?_⟩
  have hint_i : ∀ i : Fin A.nInt, ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
      ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖ ≤
        C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
    fun i => exists_norm_intPieceErr_le A hp1 hpt i
  choose Cint hCint0 hCint using hint_i
  have hlow_jm : ∀ (j : Fin A.nBdy) (m : {k // k ∈ cfg.S j}), ∃ C : ℝ, 0 < C ∧
      ∀ {T lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ p (parabolicCylinderMeasure Ω.1 T)),
        ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤
          C * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
    fun j m => exists_norm_bdyLow_le cfg hp1 hpt j m.2
  choose Clow hClow0 hClow using hlow_jm
  let Clow_tot : ℝ :=
    (∑ i : Fin A.nInt, Cint i) + (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m) + 1
  have hClow_tot_pos : 0 < Clow_tot := by
    have h1 : 0 ≤ ∑ i : Fin A.nInt, Cint i := Finset.sum_nonneg fun i _ => (hCint0 i).le
    have h2 : 0 ≤ ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ => (hClow0 j m).le
    linarith
  let lam₀ : ℝ := max 1 ((8 * Clow_tot) ^ 2)
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨lam₀, hlam₀_pos, fun {T lam} hlam hlam_ge => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  rw [parametrixDefect_apply, norm_neg, norm_uncurryCylOpenL hpt.ne]
  have herr_le : ‖parametrixErrCurried cfg T lam hlam p hpt.ne f‖ ≤
      (∑ i : Fin A.nInt, ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖) +
        (∑ j : Fin A.nBdy, ‖∑ m ∈ (cfg.S j).attach,
            bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖) +
        ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
          ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖ :=
    norm_pieceSumCLM_split_le Finset.univ Finset.univ cfg.S
      (fun i : Fin A.nInt => intPieceErrCurried A T lam hlam p hpt.ne i)
      (fun (j : Fin A.nBdy) m => bdyPieceErrCurried cfg T lam hlam p hpt.ne j m.2)
      (fun (j : Fin A.nBdy) m => bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2)
      (fun (j : Fin A.nBdy) m => bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2)
      (fun j _ m _ => bdyPieceErrCurried_eq cfg T lam hlam p hpt.ne j m.2) f
  have hbd_prin : ∑ j : Fin A.nBdy, ‖∑ m ∈ (cfg.S j).attach,
        bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤ (1 / 4 : ℝ) * ‖f‖ := by
    calc ∑ j : Fin A.nBdy, ‖∑ m ∈ (cfg.S j).attach,
            bdyPiecePrinCurried cfg T lam hlam p hpt.ne j m.2 f‖
        ≤ ∑ j : Fin A.nBdy, Cprin j * ε * ‖f‖ :=
          Finset.sum_le_sum fun j _ => hCprin j cfg hlam f
      _ = (∑ j : Fin A.nBdy, Cprin j) * ε * ‖f‖ := by simp_rw [← Finset.sum_mul]
      _ ≤ Cprin_tot * ε * ‖f‖ := by
          have hle : ∑ j : Fin A.nBdy, Cprin j ≤ Cprin_tot := by dsimp only [Cprin_tot]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle cfg.hε.le) (norm_nonneg f)
      _ ≤ Cprin_tot * (1 / (4 * Cprin_tot)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε hCprin_tot_pos.le) (norm_nonneg f)
      _ = (1 / 4 : ℝ) * ‖f‖ := by field_simp [hCprin_tot_pos.ne']
  have hlam1 : 1 ≤ lam := (le_max_left 1 _).trans hlam_ge
  have hlam_sq : (8 * Clow_tot) ^ 2 ≤ lam := (le_max_right 1 _).trans hlam_ge
  have hsqrt_ge : 8 * Clow_tot ≤ Real.sqrt lam := by
    have := Real.sqrt_le_sqrt hlam_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * Clow_tot)] at this
  have hpow_le : lam ^ (-1 / 2 : ℝ) ≤ (8 * Clow_tot)⁻¹ := by
    have hrpow : lam ^ (-1 / 2 : ℝ) = (Real.sqrt lam)⁻¹ := by
      have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [hneg, Real.rpow_neg hlam.le, Real.sqrt_eq_rpow]
    rw [hrpow]
    exact inv_anti₀ (by positivity) hsqrt_ge
  have hinv_le : lam⁻¹ ≤ (8 * Clow_tot)⁻¹ := by
    have hle : 8 * Clow_tot ≤ lam := by
      have hsq : Real.sqrt lam ≤ lam := by
        calc Real.sqrt lam = Real.sqrt lam * 1 := (mul_one _).symm
          _ ≤ Real.sqrt lam * Real.sqrt lam :=
              mul_le_mul_of_nonneg_left
                (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1) (Real.sqrt_nonneg _)
          _ = lam := Real.mul_self_sqrt hlam.le
      exact hsqrt_ge.trans hsq
    exact inv_anti₀ (by positivity) hle
  have hdecay : lam ^ (-1 / 2 : ℝ) + lam⁻¹ ≤ 1 / (4 * Clow_tot) := by
    have h1 : lam ^ (-1 / 2 : ℝ) + lam⁻¹ ≤ (8 * Clow_tot)⁻¹ + (8 * Clow_tot)⁻¹ :=
      add_le_add hpow_le hinv_le
    refine h1.trans_eq ?_
    field_simp [hClow_tot_pos.ne']
    ring
  have hbd_int : ∑ i : Fin A.nInt, ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖ ≤
      (∑ i : Fin A.nInt, Cint i) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
    calc ∑ i : Fin A.nInt, ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖
        ≤ ∑ i : Fin A.nInt, Cint i * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
          Finset.sum_le_sum fun i _ => hCint i hlam f
      _ = (∑ i : Fin A.nInt, Cint i) * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
          simp_rw [← Finset.sum_mul]
  have hbd_low : ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
        ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤
      (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m) *
        (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
    calc ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
            ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖
        ≤ ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
            Clow j m * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => hClow j m hlam f
      _ = (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m) *
            (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ := by
          simp_rw [← Finset.sum_mul]
  have hbd_int_low : (∑ i : Fin A.nInt, ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖) +
        ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
          ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖ ≤ (1 / 4 : ℝ) * ‖f‖ := by
    have hpow0 : 0 ≤ lam ^ (-1 / 2 : ℝ) + lam⁻¹ :=
      add_nonneg (Real.rpow_nonneg hlam.le _) (inv_nonneg.2 hlam.le)
    have hle_tot : (∑ i : Fin A.nInt, Cint i) +
        (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m) ≤ Clow_tot := by
      dsimp only [Clow_tot]; linarith
    calc (∑ i : Fin A.nInt, ‖intPieceErrCurried A T lam hlam p hpt.ne i f‖) +
          ∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach,
            ‖bdyPieceLowCurried cfg T lam hlam p hpt.ne j m.2 f‖
        ≤ ((∑ i : Fin A.nInt, Cint i) +
            (∑ j : Fin A.nBdy, ∑ m ∈ (cfg.S j).attach, Clow j m)) *
            (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
          (add_le_add hbd_int hbd_low).trans_eq (by ring)
      _ ≤ Clow_tot * (lam ^ (-1 / 2 : ℝ) + lam⁻¹) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_tot hpow0) (norm_nonneg f)
      _ ≤ Clow_tot * (1 / (4 * Clow_tot)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdecay hClow_tot_pos.le) (norm_nonneg f)
      _ = (1 / 4 : ℝ) * ‖f‖ := by field_simp [hClow_tot_pos.ne']
  linarith

end GlobalParametrix

end
end TauCeti.PDE
