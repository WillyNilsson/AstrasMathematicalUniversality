# V76 · Which combinations of targets can be read early?

JOINT-076. Draft for review, continuing V75. No claim of novelty or formal verification.

## Setting and claim

Take n binary properties of a hidden state. An observer may ask arbitrary noiseless binary questions. Among 2^(n+1) equiprobable states the observer must identify the state within n+1 questions. Call a subset S accessible if some such strategy reveals all properties in S after at most n questions. A strategy may depend on the target subset. Every family of accessible sets contains the empty set and is closed under taking subsets.

Conversely **every** such family can be realized, with every n-bit property vector occurring between one and three times. This classifies possible joint deadlines in this model one step before the end. In any one fixed tree the accessible sets are just all subsets of the properties it already reveals. The existential quantifier over strategies is essential.

## Proof and synthesis

Write m(x) for the number of copies of binary vector x. Every optimal tree is full, so its penultimate nodes group states in pairs. V75 specializes to a pairing test. Every count for the projected labels x restricted to S must be even. Conversely pair identical projected labels, encode the pair index in n questions and read the within-pair bit last.

Let F range over the inclusion-minimal forbidden sets, all nonempty. Start every m at two. Mark each x whose support lies inside F, toggling its mark once for each such F. There are evenly many marked vectors because every toggle set has size 2^|F|. Give half the marked vectors multiplicity one and half three. Leave all others at two.

In a projection on S, the contribution modulo two from the toggle set for F is zero if F is not contained in S. Indeed every nonempty fiber of this toggle set then has size 2^|F minus S|. Thus every permitted S passes the pairing test. For a minimal forbidden S=F, its own contribution is one at every projected label and no other minimal forbidden set contributes. Every superset also fails by downward closure. This proves the claim and gives an algorithm constructing both the population and a code for each permitted target.

An inverse description uses the parity of the number of states having ones on all coordinates of T, for every T. A projected count with ones on J and zeros on S minus J is obtained by inclusion-exclusion from those numbers for J ⊆ T ⊆ S. Hence the minimal forbidden sets are precisely the minimal subsets with odd all-ones count. This is a finite Boolean inversion argument.

## Examples and scope

With three properties, take the sole forbidden set to be the triple. The code generator returns multiplicities 1,3,1,3,1,3,1,3 in integer order. Any pair can be known by question three out of four. No strategy determines the triple then. With any n the same construction for the full set excludes an inference from all proper subcollections to the whole. Even the individual measurements are allowed without restriction.

For a statistical reading, place an exponential family on the states with the properties as sufficient statistics and work at zero parameter. For each requested subvector of parameters hold the others fixed. Equality of full and reported Fisher matrices for that subvector is equivalent to measurability of every corresponding centered score by V75, hence to exactly this same access test. Treating the other parameters as unknown nuisance effects changes the scores and is outside this claim.

Run python3 diagnostics/recovery76.py for two examples. Run python3 diagnostics/check76.py for all 167 nonvoid downward-closed families on four properties, covering 2672 family and subset combinations. The diagnostic enumerates families directly, tests parity and replays positive witnesses by checking full code bijections and all pair labels.

Handoff. Exact access can fail because of a single unpaired state. Quantify how much loss this causes before inferring statistical importance from the size of the delay. Restricted observation families may have additional obstructions.
