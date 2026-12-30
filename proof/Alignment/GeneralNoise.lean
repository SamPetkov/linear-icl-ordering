import Alignment.GeneralDerivative
import Alignment.GeneralFixed

/-! The original implicit coefficient A as an actual local function of σ.
Local uniqueness makes the derivatives independent of the extension away
from the chosen neighborhood. -/
noncomputable section
namespace ICLShort
open Filter

variable {n : ℕ} (μ : Law n) {κ s x u a d ρ τ : ℝ} {a₁ a₂ : ℝ → ℝ}

def coefficient (κ u a : ℝ) : Prop :=
  0 < a ∧ a = 1 - (1 - u * directM μ a u) / κ

def branch (κ u : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ᶠ z in nhds u, coefficient μ κ z (A z)

def rawM (A : ℝ → ℝ) (u : ℝ) : ℝ := directM μ (A u) u
def rawF (A : ℝ → ℝ) (x u : ℝ) : ℝ := 1 / (A u * x + u)
def rawNum (A : ℝ → ℝ) (u d ρ : ℝ) : ℝ :=
  ρ + u - u ^ 2 * rawM μ A u -
    (u-d) * (1 - 2 * u * rawM μ A u - u ^ 2 * deriv (rawM μ A) u)
def rawDen (A : ℝ → ℝ) (u d τ : ℝ) : ℝ :=
  τ - (1 - 2 * (u-d) * rawM μ A u - (u-d) ^ 2 * deriv (rawM μ A) u)
def rawQ (A : ℝ → ℝ) (u d ρ τ : ℝ) : ℝ := rawNum μ A u d ρ / rawDen μ A u d τ
def rawCost (A : ℝ → ℝ) (u d ρ τ x : ℝ) : ℝ :=
  rawQ μ A u d ρ τ * rawF A x u +
    (rawQ μ A u d ρ τ * (u-d) - u ^ 2) * deriv (rawF A x) u

theorem coefficient_eq (hs : 0 < s) (hp : 0 < σ μ κ s) :
    coefficient μ κ (σ μ κ s) (1 - h μ s / κ) := by
  refine ⟨pos_of_mul_pos_right hp hs.le, ?_⟩
  have hm : directM μ (1 - h μ s / κ) (σ μ κ s) = M μ κ s := (M_eq μ hs).symm
  rw [hm]
  unfold M
  rw [mul_div_cancel₀ _ hp.ne', sub_sub_cancel]

theorem coefficient_scale (hu : 0 < u) (ha : coefficient μ κ u a) :
    σ μ κ (u/a) = u := by
  obtain ⟨ha, he⟩ := ha
  rw [direct_avg μ ha hu, sub_sub_cancel] at he
  unfold σ
  rw [← he, div_mul_cancel₀ _ ha.ne']

theorem coefficient_unique (hκ : 0 < κ) (hu : 0 < u) {a' : ℝ}
    (ha : coefficient μ κ u a) (ha' : coefficient μ κ u a') : a = a' := by
  have hp := coefficient_scale μ hu ha
  have hp' := coefficient_scale μ hu ha'
  have hm : u/a = u/a' := by
    rcases lt_trichotomy (u/a) (u/a') with hlt | heq | hgt
    · have hlt' := (sigma_mono μ hκ (div_pos hu ha.1) (hu.trans_eq hp.symm) hlt).1
      linarith only [hlt', hp, hp']
    · exact heq
    · have hlt' := (sigma_mono μ hκ (div_pos hu ha'.1) (hu.trans_eq hp'.symm) hgt).1
      linarith only [hlt', hp, hp']
  exact (mul_left_cancel₀ hu.ne' ((div_eq_div_iff ha.1.ne' ha'.1.ne').mp hm)).symm

theorem branches_agree (hκ : 0 < κ) (hu : 0 < u)
    (h₁ : branch μ κ u a₁) (h₂ : branch μ κ u a₂) :
    a₁ =ᶠ[nhds u] a₂ := by
  exact ((lt_mem_nhds hu).and (h₁.and h₂)).mono fun _ hz =>
    coefficient_unique μ hκ hz.1 hz.2.1 hz.2.2

theorem branches_exist (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s) :
    ∃ A : ℝ → ℝ, branch μ κ (σ μ κ s) A := by
  obtain ⟨g, _, hg, _⟩ := noise_derivatives μ hκ hs hp
  refine ⟨fun z => 1 - h μ (g z) / κ, ?_⟩
  refine (hg.and (lt_mem_nhds hp)).mono ?_
  intro z hz
  have hc := coefficient_eq μ hz.1.1 (hz.2.trans_eq hz.1.2.symm)
  rw [hz.1.2] at hc
  exact hc

theorem branch_value (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    a₁ (σ μ κ s) = 1 - h μ s / κ :=
  coefficient_unique μ hκ hp hb.self_of_nhds (coefficient_eq μ hs hp)

theorem rawM_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) : rawM μ a₁ (σ μ κ s) = M μ κ s := by
  unfold rawM
  rw [branch_value μ hκ hs hp hb]
  exact (M_eq μ hs).symm

theorem rawF_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) : rawF a₁ x (σ μ κ s) = F μ κ s x := by
  unfold rawF
  rw [branch_value μ hκ hs hp hb]
  rfl

theorem direct_derivatives (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    HasDerivAt (rawM μ a₁) (M' μ κ s) (σ μ κ s) ∧
    ∀ x : ℝ, 0 ≤ x → HasDerivAt (rawF a₁ x) (F' μ κ s x) (σ μ κ s) := by
  obtain ⟨g, _, hg, _, hm, hf⟩ := noise_derivatives μ hκ hs hp
  have he : ∀ᶠ u in nhds (σ μ κ s), 0 < g u ∧ σ μ κ (g u) = u ∧
      a₁ u = 1 - h μ (g u) / κ := by
    refine (hg.and ((lt_mem_nhds hp).and hb)).mono ?_
    rintro u ⟨⟨hs', he⟩, hu, hb'⟩
    have hc := coefficient_eq μ hs' (hu.trans_eq he.symm)
    rw [he] at hc
    exact ⟨hs', he, coefficient_unique μ hκ hu hb' hc⟩
  constructor
  · apply hm.congr_of_eventuallyEq
    refine he.mono ?_
    rintro u ⟨hu, he', ha⟩
    change directM μ (a₁ u) u = M μ κ (g u)
    rw [ha, M_eq μ hu]
    unfold directM F
    simp_rw [he']
  · intro x hx
    apply (hf x hx).congr_of_eventuallyEq
    refine he.mono ?_
    rintro u ⟨_, he', ha⟩
    change 1 / (a₁ u * x + u) = F μ κ (g u) x
    unfold F
    rw [ha, he']

theorem rawDen_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    rawDen μ a₁ (σ μ κ s) d τ = qden μ κ s d τ := by
  unfold rawDen
  rw [rawM_eq μ hκ hs hp hb, (direct_derivatives μ hκ hs hp hb).1.deriv]
  rfl

theorem rawQ_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) :
    rawQ μ a₁ (σ μ κ s) d ρ τ = q μ κ s d ρ τ := by
  unfold rawQ rawNum
  rw [rawDen_eq μ hκ hs hp hb, rawM_eq μ hκ hs hp hb, (direct_derivatives μ hκ hs hp hb).1.deriv]
  rfl

theorem rawCost_eq (hκ : 0 < κ) (hs : 0 < s) (hp : 0 < σ μ κ s)
    (hb : branch μ κ (σ μ κ s) a₁) (hx : 0 ≤ x) :
    rawCost μ a₁ (σ μ κ s) d ρ τ x = cost μ κ s d ρ τ x := by
  unfold rawCost
  rw [rawQ_eq μ hκ hs hp hb, rawF_eq μ hκ hs hp hb, ((direct_derivatives μ hκ hs hp hb).2 x hx).deriv]
  rfl

end ICLShort
