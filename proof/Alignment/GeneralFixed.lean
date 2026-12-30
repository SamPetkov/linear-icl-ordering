import Alignment.GeneralResolvent

/-! Equivalence with the original implicit equations, including uniqueness
of the positive pair (A,t). The quantifiers here are over original solutions,
so there is no assumption that a given solution has a normalized representation. -/

noncomputable section
namespace ICLShort

variable {n : ℕ} (μ : Law n) {κ s d τ a t : ℝ}

def directM (a u : ℝ) : ℝ := ∑ i, μ.p i * (1 / (a * μ.x i + u))

def solves (κ d τ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧
  p.1 = 1 - (1 - (p.2+d) * directM μ p.1 (p.2+d)) / κ ∧
  p.2 * directM μ p.1 (p.2+d) = 1 - τ

def original (κ s d : ℝ) : ℝ × ℝ := (1 - h μ s / κ, tEff μ κ s d)

theorem direct_avg (ha : 0 < a) (hu : 0 < t) :
    t * directM μ a t = 1 - h μ (t/a) := by
  unfold directM h
  have he : 1 - (∑ i, μ.p i * y (t/a) (μ.x i)) =
      ∑ i, (μ.p i - μ.p i * y (t/a) (μ.x i)) := by
    rw [Finset.sum_sub_distrib, μ.mass]
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := μ.hx i
  have ht := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hi) hu
  have ht' := add_pos_of_pos_of_nonneg (div_pos hu ha) hi
  unfold y
  field_simp
  ring

theorem as_original (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s)
    (he : ratio μ κ s d = τ) : solves μ κ d τ (original μ κ s d) := by
  have hp' := hd.trans hp
  have ha := pos_of_mul_pos_right hp' hs.le
  have ht := sub_pos.mpr hp
  have hm : directM μ (1 - h μ s / κ) (σ μ κ s) = M μ κ s :=
    (M_eq μ hs).symm
  unfold solves original
  dsimp only [tEff]
  rw [sub_add_cancel, hm]
  refine ⟨ha, ht, ?_, ?_⟩
  · unfold M
    rw [mul_div_cancel₀ _ hp'.ne', sub_sub_cancel]
  · rw [← he]
    unfold M ratio ε
    field_simp
    ring

theorem from_original (hd : 0 < d) {p : ℝ × ℝ} (hsol : solves μ κ d τ p) :
    ∃ s : ℝ, 0 < s ∧ d < σ μ κ s ∧ ratio μ κ s d = τ ∧ original μ κ s d = p := by
  rcases p with ⟨a,t⟩
  change 0 < a ∧ 0 < t ∧ a = 1 - (1 - (t+d) * directM μ a (t+d)) / κ ∧
    t * directM μ a (t+d) = 1 - τ at hsol
  obtain ⟨ha, ht, ha', ht'⟩ := hsol
  have hp := add_pos ht hd
  have hm := direct_avg μ ha hp
  rw [hm, sub_sub_cancel] at ha'
  have hσ : σ μ κ ((t+d)/a) = t+d := by
    unfold σ
    rw [← ha', div_mul_cancel₀ _ ha.ne']
  refine ⟨(t+d)/a, div_pos hp ha, by rw [hσ]; linarith, ?_, ?_⟩
  · unfold ratio ε
    rw [hσ, ← hm]
    have hmain : (1 - d/(t+d)) * ((t+d) * directM μ a (t+d)) = t * directM μ a (t+d) := by
      field_simp
      ring
    rw [hmain, ht', sub_sub_cancel]
  · unfold original tEff
    rw [hσ, ← ha', add_sub_cancel_right]

theorem unique_original (hκ : 0 < κ) (hd : 0 < d) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃! p : ℝ × ℝ, solves μ κ d τ p := by
  obtain ⟨s, ⟨hs, hp, he⟩, hu⟩ := unique_scale μ hκ hd hτ hτ'
  refine ⟨original μ κ s d, as_original μ hs hd hp he, ?_⟩
  intro p hsol
  obtain ⟨r, hr, hp', he', hr'⟩ := from_original μ hd hsol
  rw [← hr', hu r ⟨hr, hp', he'⟩]

theorem ratio_open (hs : 0 < s) (hd : 0 < d) (hp : d < σ μ κ s) :
    0 < ratio μ κ s d ∧ ratio μ κ s d < 1 := by
  obtain ⟨h0, hh, h1, _⟩ := moments μ hs
  have he : 0 < ε μ κ s d := div_pos hd (hd.trans hp)
  have he' : 0 < 1 - ε μ κ s d := v_pos μ hd hp
  have hlt := mul_pos he (sub_pos.mpr h1)
  have hlt' := mul_pos he' (sub_pos.mpr h1)
  unfold ratio
  constructor <;> linarith only [h0, hh, hlt, hlt']

end ICLShort
