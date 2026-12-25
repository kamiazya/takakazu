import importlib.util, sys, collections
spec = importlib.util.spec_from_file_location("oracle", sys.argv[1]); O = importlib.util.module_from_spec(spec); spec.loader.exec_module(O)
R = O.Rules()
trig = collections.Counter(); serving_ranges=collections.Counter()
for pi in range(len(O.POLICIES)):
  pol=O.POLICIES[pi]
  for di,(a,b) in enumerate(O.D_LISTS):
    for ri in range(len(O.R_KINDS)):
      cs=O.cell_claims((a,b),ri); sel=R.select(pol,cs)
      if sel["decision"]!="chosen": continue
      o=O.OFFER[sel["offer"]]; reqs=O.plan_requirements(pol,o)
      lists=[pol["ownAllowed"]]+([pol["further"]] if pol["further"] is not None else [])
      union=[x for xs in lists for x in xs]
      if R.adopted(dict(reqs[0],allowed=union),cs)!=R.adopted(reqs[0],cs):
        # which records carry the extra name
        extra=[x for x in R.adopted(dict(reqs[0],allowed=union),cs) if x not in reqs[0]["allowed"]]
        for i in (a,b):
          if i!=O.ABSENT:
            st,as_,subj,rng=O.D_KINDS[i]
            if any(x in as_ for x in extra) or (st=="assumed"): trig[(sel["offer"],st,rng,subj)]+=1
print(sorted(trig.items()))
